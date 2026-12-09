import LeanSVM.Verify.Layout
import LeanSVM.Verify.Specs

set_option warningAsError true

open LeanSVM LeanSVM.Verify

namespace Foundra.SpendQuota

abbrev quotaSize : UInt64 := 72
abbrev authorityOffset : UInt64 := 8
abbrev budgetOffset : UInt64 := 40
abbrev perRequestOffset : UInt64 := 48
abbrev reservedOffset : UInt64 := 56
abbrev sequenceOffset : UInt64 := 64

abbrev unexpectedSequence : UInt64 := 1
abbrev invalidAmount : UInt64 := 2
abbrev budgetExceeded : UInt64 := 3

/-- Validate a reservation without changing any state. Return the new total and sequence. -/
@[inline] def reserve (budget perRequest reserved expected sequence amount : UInt64) :
    SolanaM (UInt64 × UInt64) :=
  let total := reserved + amount
  let following := expected + 1
  if sequence ≠ expected then SolanaM.fail unexpectedSequence
  else if amount = 0 ∨ perRequest < amount then SolanaM.fail invalidAmount
  else if total < reserved ∨ following ≤ expected then SolanaM.fail Err.arithmeticOverflow
  else if budget < total then SolanaM.fail budgetExceeded
  else SolanaM.pure (total, following)

theorem staleSequenceUnchanged (budget perRequest reserved expected sequence amount : UInt64) (s : SvmState)
    (stale : sequence ≠ expected) :
    reserve budget perRequest reserved expected sequence amount s = .err unexpectedSequence s := by
  simp [reserve, stale, SolanaM.fail]

theorem successfulReservation (budget perRequest reserved expected sequence amount total following : UInt64)
    (s result : SvmState)
    (accepted : reserve budget perRequest reserved expected sequence amount s = .ok (total, following) result) :
    sequence = expected ∧ 0 < amount ∧ amount ≤ perRequest ∧
    total.toNat = reserved.toNat + amount.toNat ∧ total ≤ budget ∧
    following = expected + 1 ∧ expected < following ∧ result = s := by
  by_cases stale : sequence ≠ expected
  · simp [reserve, stale, SolanaM.fail] at accepted
  by_cases invalid : amount = 0 ∨ perRequest < amount
  · simp [reserve, stale, invalid, SolanaM.fail] at accepted
  by_cases overflow : reserved + amount < reserved ∨ expected + 1 ≤ expected
  · simp [reserve, stale, invalid, overflow, SolanaM.fail] at accepted
  by_cases exceeded : budget < reserved + amount
  · simp [reserve, stale, invalid, overflow, exceeded, SolanaM.fail] at accepted
  simp [reserve, stale, invalid, overflow, exceeded, SolanaM.pure] at accepted
  rcases accepted with ⟨⟨totalEq, nextEq⟩, stateEq⟩
  subst total
  subst following
  have amountFits : ¬ perRequest < amount := fun h => invalid (Or.inr h)
  have totalFits : ¬ reserved + amount < reserved := fun h => overflow (Or.inl h)
  have sequenceFits : ¬ expected + 1 ≤ expected := fun h => overflow (Or.inr h)
  have noWrap := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp totalFits)
  have amountBound := UInt64.toNat_lt amount
  have reservedBound := UInt64.toNat_lt reserved
  rw [UInt64.toNat_add] at noWrap
  have exactTotal : (reserved + amount).toNat = reserved.toNat + amount.toNat := by
    rw [UInt64.toNat_add]
    omega
  exact ⟨Decidable.not_not.mp stale,
    UInt64.pos_iff_ne_zero.mpr (fun h => invalid (Or.inl h)),
    UInt64.not_lt.mp amountFits, exactTotal, UInt64.not_lt.mp exceeded,
    rfl, UInt64.not_le.mp sequenceFits, stateEq.symm⟩

@[inline] def initializeQuota (quota authority : AccountView) (budget perRequest : UInt64) :
    SolanaM Unit := do
  AccountView.requireSigner quota
  let version ← AccountView.readDataU64 quota 0
  SolanaM.require (version == 0) Err.accountAlreadyInitialized
  SolanaM.require (perRequest != 0 && perRequest <= budget) Err.invalidArgument
  pubkeyCopy (AccountView.dataPtr quota + authorityOffset) (AccountView.keyPtr authority)
  AccountView.writeDataU64 quota budgetOffset budget
  AccountView.writeDataU64 quota perRequestOffset perRequest
  AccountView.writeDataU64 quota reservedOffset 0
  AccountView.writeDataU64 quota sequenceOffset 1
  AccountView.writeDataU64 quota 0 1

@[inline] def reserveQuota (quota authority : AccountView) (sequence amount : UInt64) :
    SolanaM Unit := do
  let version ← AccountView.readDataU64 quota 0
  SolanaM.require (version == 1) Err.uninitializedAccount
  requireKeyEq (AccountView.dataPtr quota + authorityOffset) (AccountView.keyPtr authority) Err.incorrectProgramId
  let budget ← AccountView.readDataU64 quota budgetOffset
  let perRequest ← AccountView.readDataU64 quota perRequestOffset
  let reserved ← AccountView.readDataU64 quota reservedOffset
  let expected ← AccountView.readDataU64 quota sequenceOffset
  let (total, following) ← reserve budget perRequest reserved expected sequence amount
  AccountView.writeDataU64 quota reservedOffset total
  AccountView.writeDataU64 quota sequenceOffset following

def entrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  SolanaM.require (count == 2) Err.invalidArgument
  let (quota, authority, ix, programId) ← Input.parse2 input
  SolanaM.require (ix.len == 24) Err.invalidInstructionData
  AccountView.requireNonDup quota
  AccountView.requireNonDup authority
  AccountView.requireWritable quota
  AccountView.requireSigner authority
  requireKeyEq (AccountView.ownerPtr quota) programId Err.illegalOwner
  let size ← AccountView.dataLen quota
  SolanaM.require (size == quotaSize) Err.invalidAccountData
  let operation ← loadU64 ix.ptr 0
  let first ← loadU64 ix.ptr 8
  let second ← loadU64 ix.ptr 16
  if operation == 1 then initializeQuota quota authority first second
  else if operation == 2 then reserveQuota quota authority first second
  else SolanaM.fail Err.invalidInstructionData

private theorem reserveQuotaStep (quota authority : AccountView) (sequence amount : UInt64)
    (state : SvmState) :
    let base := AccountView.dataPtr quota
    reserveQuota quota authority sequence amount state =
      if state.readU64 base ≠ 1 then .err Err.uninitializedAccount state
      else if readPubkey state (base + authorityOffset) ≠ readPubkey state (AccountView.keyPtr authority)
        then .err Err.incorrectProgramId state
      else match reserve (state.readU64 (base + budgetOffset))
          (state.readU64 (base + perRequestOffset)) (state.readU64 (base + reservedOffset))
          (state.readU64 (base + sequenceOffset)) sequence amount state with
        | .ok values next =>
          .ok () ((next.writeU64 (base + reservedOffset) values.1).writeU64 (base + sequenceOffset) values.2)
        | .err code next => .err code next := by
  let keyPtr := quota + ABI.accDataOffset + authorityOffset
  have keyCheck := (pubkeyEq_ok_iff keyPtr (AccountView.keyPtr authority)
    (decide (readPubkey state keyPtr = readPubkey state (AccountView.keyPtr authority)))
    state state).mpr ⟨rfl, rfl⟩
  by_cases initialized : state.readU64 (quota + ABI.accDataOffset) = 1
  · by_cases key : readPubkey state keyPtr = readPubkey state (AccountView.keyPtr authority)
    · simp [reserveQuota, requireKeyEq, AccountView.readDataU64, AccountView.writeDataU64, rawLoadU64,
        rawStoreU64, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, ← UInt64.add_assoc,
        AccountView.dataPtr, initialized,
        show pubkeyEq (quota + ABI.accDataOffset + authorityOffset) authority.keyPtr state = _ from keyCheck,
        key, show readPubkey state (quota + ABI.accDataOffset + authorityOffset) = _ from key]
      let base := quota + ABI.accDataOffset
      generalize reserve (state.readU64 (base + budgetOffset)) (state.readU64 (base + perRequestOffset))
        (state.readU64 (base + reservedOffset)) (state.readU64 (base + sequenceOffset)) sequence amount state = outcome
      cases outcome <;> rfl
    · simp [reserveQuota, requireKeyEq, AccountView.readDataU64, rawLoadU64, Bind.bind,
        SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, AccountView.dataPtr, initialized,
        show pubkeyEq (quota + ABI.accDataOffset + authorityOffset) authority.keyPtr state = _ from keyCheck,
        key, show readPubkey state (quota + ABI.accDataOffset + authorityOffset) ≠ _ from key]
  · simp [reserveQuota, AccountView.readDataU64, rawLoadU64, Bind.bind, SolanaM.bind,
      SolanaM.require, SolanaM.fail, AccountView.dataPtr, initialized]

private theorem reserveError (budget cap reserved expected sequence amount code : UInt64)
    (state next : SvmState) (failed : reserve budget cap reserved expected sequence amount state = .err code next) :
    code ≠ 0 ∧ next = state := by
  unfold reserve at failed
  split at failed
  · cases failed; exact ⟨by decide, rfl⟩
  · split at failed
    · cases failed; exact ⟨by decide, rfl⟩
    · split at failed
      · cases failed; exact ⟨by decide, rfl⟩
      · split at failed
        · cases failed; exact ⟨by decide, rfl⟩
        · cases failed

/-- On a valid account buffer a reservation writes the exact new total and sequence.
    The version, lifetime budget and per-request cap retain their original values. -/
theorem reserveQuotaMonotone (quota authority : AccountView) (sequence amount : UInt64)
    (state result : SvmState) (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (reserveQuota quota authority sequence amount) state = (0, result)) :
    let base := AccountView.dataPtr quota
    let reserved := state.readU64 (base + reservedOffset)
    let total := result.readU64 (base + reservedOffset)
    let expected := state.readU64 (base + sequenceOffset)
    let following := result.readU64 (base + sequenceOffset)
    reserved ≤ total ∧ total ≤ state.readU64 (base + budgetOffset) ∧
    total.toNat = reserved.toNat + amount.toNat ∧ 0 < amount ∧ amount ≤ state.readU64 (base + perRequestOffset) ∧
    sequence = expected ∧ following = expected + 1 ∧ expected < following ∧
    result.readU64 (base + budgetOffset) = state.readU64 (base + budgetOffset) ∧
    result.readU64 (base + perRequestOffset) = state.readU64 (base + perRequestOffset) ∧
    result.readU64 base = 1 := by
  let base := AccountView.dataPtr quota
  let budget := state.readU64 (base + budgetOffset)
  let cap := state.readU64 (base + perRequestOffset)
  let reserved := state.readU64 (base + reservedOffset)
  let expected := state.readU64 (base + sequenceOffset)
  change base.toNat + 72 ≤ 2 ^ 64 at fits
  have step := reserveQuotaStep quota authority sequence amount state
  unfold SolanaM.runEntry at accepted
  by_cases initialized : state.readU64 (AccountView.dataPtr quota) = 1
  · by_cases key : readPubkey state (AccountView.dataPtr quota + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority)
    · simp only [initialized, key, ne_self_iff_false, ↓reduceIte] at step
      change reserveQuota quota authority sequence amount state =
        (match reserve budget cap reserved expected sequence amount state with
        | .ok values next =>
          .ok () ((next.writeU64 (base + reservedOffset) values.1).writeU64 (base + sequenceOffset) values.2)
        | .err code next => .err code next) at step
      cases outcome : reserve budget cap reserved expected sequence amount state with
      | err code next =>
        have rejected := reserveError _ _ _ _ _ _ _ _ _ outcome
        rw [step, outcome] at accepted
        exact (rejected.1 (congrArg Prod.fst accepted)).elim
      | ok values next =>
        obtain ⟨total, following⟩ := values
        obtain ⟨requested, positive, amountFits, exactTotal, budgetFits, advance, increases, sameState⟩ :=
          successfulReservation _ _ _ _ _ _ _ _ _ _ outcome
        rw [step, outcome, sameState] at accepted
        have resultEq : result =
            (state.writeU64 (base + reservedOffset) total).writeU64 (base + sequenceOffset) following :=
          (congrArg Prod.snd accepted).symm
        have field (s : SvmState) (readOff writeOff val : UInt64)
            (disjoint : FieldSpan.disjoint ⟨readOff, 8⟩ ⟨writeOff, 8⟩ = true)
            (readFits : readOff.toNat + 8 ≤ 72) (writeFits : writeOff.toNat + 8 ≤ 72) :=
          readU64_writeU64_field_disj s base readOff writeOff val disjoint (by omega) (by omega)
        have reservedEq : result.readU64 (base + reservedOffset) = total := by
          rw [resultEq, field _ reservedOffset sequenceOffset _ (by decide) (by decide) (by decide),
            SvmState.readU64_writeU64_same]
        have sequenceEq : result.readU64 (base + sequenceOffset) = following := by
          rw [resultEq, SvmState.readU64_writeU64_same]
        have budgetEq : result.readU64 (base + budgetOffset) = budget := by
          rw [resultEq, field _ budgetOffset sequenceOffset _ (by decide) (by decide) (by decide),
            field _ budgetOffset reservedOffset _ (by decide) (by decide) (by decide)]
        have capEq : result.readU64 (base + perRequestOffset) = cap := by
          rw [resultEq, field _ perRequestOffset sequenceOffset _ (by decide) (by decide) (by decide),
            field _ perRequestOffset reservedOffset _ (by decide) (by decide) (by decide)]
        have versionEq : result.readU64 base = 1 := by
          calc
            result.readU64 base = result.readU64 (base + 0) := by simp
            _ = state.readU64 (base + 0) := by
              rw [resultEq, field _ 0 sequenceOffset _ (by decide) (by decide) (by decide),
                field _ 0 reservedOffset _ (by decide) (by decide) (by decide)]
            _ = 1 := by simpa [base] using initialized
        have monotone : reserved ≤ total := UInt64.le_iff_toNat_le.mpr (by omega)
        dsimp only
        rw [reservedEq, sequenceEq]
        exact ⟨monotone, budgetFits, exactTotal, positive, amountFits, requested, advance,
          increases, budgetEq, capEq, versionEq⟩
    · rw [show reserveQuota quota authority sequence amount state = .err Err.incorrectProgramId state by
        simpa [initialized, key] using step] at accepted
      simp [Err.incorrectProgramId] at accepted
  · rw [show reserveQuota quota authority sequence amount state = .err Err.uninitializedAccount state by
      simpa [initialized] using step] at accepted
    simp [Err.uninitializedAccount] at accepted

/-- Every rejected reservation preserves the entire account and VM state. -/
theorem reserveQuotaFailureUnchanged (quota authority : AccountView) (sequence amount : UInt64)
    (state : SvmState) (failed : (SolanaM.runEntry (reserveQuota quota authority sequence amount) state).1 ≠ 0) :
    (SolanaM.runEntry (reserveQuota quota authority sequence amount) state).2 = state := by
  have step := reserveQuotaStep quota authority sequence amount state
  rw [SolanaM.runEntry, step] at failed ⊢
  by_cases initialized : state.readU64 (AccountView.dataPtr quota) = 1
  · by_cases key : readPubkey state (AccountView.dataPtr quota + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority)
    · simp only [initialized, key, ne_self_iff_false, ↓reduceIte] at failed ⊢
      let base := AccountView.dataPtr quota
      cases outcome : reserve (state.readU64 (base + budgetOffset)) (state.readU64 (base + perRequestOffset))
          (state.readU64 (base + reservedOffset)) (state.readU64 (base + sequenceOffset)) sequence amount state with
      | err code next =>
        dsimp only [base] at outcome
        exact (reserveError _ _ _ _ _ _ _ _ _ outcome).2
      | ok values next =>
        dsimp only [base] at outcome
        simp [outcome] at failed
    · simp [initialized, key]
  · simp [initialized]

/-- With the authorized key, an initialized account rejects every stale sequence. -/
theorem reserveQuotaRejectsReplay (quota authority : AccountView) (sequence amount : UInt64)
    (state : SvmState)
    (initialized : state.readU64 (AccountView.dataPtr quota) = 1)
    (key : readPubkey state (AccountView.dataPtr quota + authorityOffset) =
      readPubkey state (AccountView.keyPtr authority))
    (stale : sequence ≠ state.readU64 (AccountView.dataPtr quota + sequenceOffset)) :
    SolanaM.runEntry (reserveQuota quota authority sequence amount) state = (unexpectedSequence, state) := by
  have step := reserveQuotaStep quota authority sequence amount state
  rw [SolanaM.runEntry, step]
  simp [initialized, key, staleSequenceUnchanged _ _ _ _ _ _ _ stale]

/-- Stale sequences cannot succeed even if the version or authority checks fail earlier. -/
theorem reserveQuotaStaleUnchanged (quota authority : AccountView) (sequence amount : UInt64)
    (state : SvmState)
    (stale : sequence ≠ state.readU64 (AccountView.dataPtr quota + sequenceOffset)) :
    let (code, after) := SolanaM.runEntry (reserveQuota quota authority sequence amount) state
    code ≠ 0 ∧ after = state := by
  by_cases initialized : state.readU64 (AccountView.dataPtr quota) = 1
  · by_cases key : readPubkey state (AccountView.dataPtr quota + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority)
    · simp [reserveQuotaRejectsReplay _ _ _ _ _ initialized key stale, unexpectedSequence]
    · simp [SolanaM.runEntry, reserveQuotaStep, initialized, key, Err.incorrectProgramId]
  · simp [SolanaM.runEntry, reserveQuotaStep, initialized, Err.uninitializedAccount]

/-- A successful account update makes the accepted sequence stale immediately. -/
theorem reserveQuotaCannotReplay (quota authority : AccountView) (sequence amount : UInt64)
    (state result : SvmState) (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (reserveQuota quota authority sequence amount) state = (0, result)) :
    let (code, after) := SolanaM.runEntry (reserveQuota quota authority sequence amount) result
    code ≠ 0 ∧ after = result := by
  obtain ⟨_, _, _, _, _, requested, _, advances, _, _, _⟩ :=
    reserveQuotaMonotone quota authority sequence amount state result fits accepted
  apply reserveQuotaStaleUnchanged
  intro sameSequence
  rw [← requested, ← sameSequence] at advances
  exact UInt64.lt_irrefl _ advances

/-- Model successive `reserveQuota` calls on one account, collecting accepted amounts in order. -/
def runReservationTrace (quota authority : AccountView) (state : SvmState) :
    List (UInt64 × UInt64) → SvmState × List UInt64
  | [] => (state, [])
  | (sequence, amount) :: remaining =>
    let (code, after) := SolanaM.runEntry (reserveQuota quota authority sequence amount) state
    let (result, accepted) := runReservationTrace quota authority after remaining
    (result, if code = 0 then amount :: accepted else accepted)

/-- Across any finite trace, only accepted requests count toward the original budget and
    advance the sequence. Rejected requests preserve the state. -/
theorem reserveQuotaTraceAccounting (quota authority : AccountView) (state : SvmState)
    (attempts : List (UInt64 × UInt64))
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (withinBudget : state.readU64 (AccountView.dataPtr quota + reservedOffset) ≤
      state.readU64 (AccountView.dataPtr quota + budgetOffset)) :
    let base := AccountView.dataPtr quota
    let result := (runReservationTrace quota authority state attempts).1
    let accepted := (runReservationTrace quota authority state attempts).2
    (result.readU64 (base + reservedOffset)).toNat =
      (state.readU64 (base + reservedOffset)).toNat + (accepted.map UInt64.toNat).sum ∧
    result.readU64 (base + reservedOffset) ≤ state.readU64 (base + budgetOffset) ∧
    (result.readU64 (base + sequenceOffset)).toNat =
      (state.readU64 (base + sequenceOffset)).toNat + accepted.length ∧
    result.readU64 (base + budgetOffset) = state.readU64 (base + budgetOffset) ∧
    result.readU64 (base + perRequestOffset) = state.readU64 (base + perRequestOffset) := by
  induction attempts generalizing state with
  | nil => simp [runReservationTrace, withinBudget]
  | cons request remaining ih =>
    obtain ⟨sequence, amount⟩ := request
    cases step : SolanaM.runEntry (reserveQuota quota authority sequence amount) state with
    | mk code after =>
      by_cases success : code = 0
      · subst code
        obtain ⟨_, nextBound, nextTotal, _, _, _, nextSequence, advances, sameBudget, sameCap, _⟩ :=
          reserveQuotaMonotone quota authority sequence amount state after fits step
        have afterBound : after.readU64 (AccountView.dataPtr quota + reservedOffset) ≤
            after.readU64 (AccountView.dataPtr quota + budgetOffset) := by
          rwa [sameBudget]
        have sequenceAdvance :
            (after.readU64 (AccountView.dataPtr quota + sequenceOffset)).toNat =
              (state.readU64 (AccountView.dataPtr quota + sequenceOffset)).toNat + 1 := by
          have strict := UInt64.lt_iff_toNat_lt.mp advances
          have limit := UInt64.toNat_lt (state.readU64 (AccountView.dataPtr quota + sequenceOffset))
          simp only [nextSequence, UInt64.toNat_add, show (1 : UInt64).toNat = 1 by decide] at strict ⊢
          omega
        obtain ⟨total, bound, finalSequence, budget, cap⟩ := ih after afterBound
        simp only [runReservationTrace, step, ↓reduceIte, List.map_cons, List.sum_cons, List.length_cons]
        refine ⟨?_, ?_, ?_, budget.trans sameBudget, cap.trans sameCap⟩
        · rw [total, nextTotal]
          omega
        · rwa [← sameBudget]
        · rw [finalSequence, sequenceAdvance]
          omega
      · have rejected : (SolanaM.runEntry (reserveQuota quota authority sequence amount) state).1 ≠ 0 := by
          rwa [step]
        have unchanged : after = state := by
          simpa only [step] using reserveQuotaFailureUnchanged quota authority sequence amount state rejected
        simpa only [runReservationTrace, step, success, ↓reduceIte, unchanged] using ih state withinBudget

/-- An accepted sequence stays stale after any number of intervening reservation attempts. -/
theorem reserveQuotaCannotReplayAfterTrace (quota authority : AccountView) (sequence amount : UInt64)
    (state after : SvmState) (attempts : List (UInt64 × UInt64))
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (reserveQuota quota authority sequence amount) state = (0, after)) :
    let result := (runReservationTrace quota authority after attempts).1
    let (code, replayed) := SolanaM.runEntry (reserveQuota quota authority sequence amount) result
    code ≠ 0 ∧ replayed = result := by
  obtain ⟨_, bound, _, _, _, requested, _, advances, budget, _, _⟩ :=
    reserveQuotaMonotone quota authority sequence amount state after fits accepted
  have afterBound : after.readU64 (AccountView.dataPtr quota + reservedOffset) ≤
      after.readU64 (AccountView.dataPtr quota + budgetOffset) := by
    rwa [budget]
  obtain ⟨_, _, sequenceTotal, _, _⟩ := reserveQuotaTraceAccounting quota authority after attempts fits afterBound
  apply reserveQuotaStaleUnchanged
  intro replay
  have increase := UInt64.lt_iff_toNat_lt.mp advances
  have repeated := congrArg UInt64.toNat (requested.symm.trans replay)
  omega

/-- A signed attempt to initialize a nonzero version leaves all bytes unchanged. -/
theorem initializeQuotaOnce (quota authority : AccountView) (budget perRequest : UInt64)
    (state : SvmState) (signed : state.readU8 (quota + ABI.accIsSignerOffset) ≠ 0)
    (initialized : state.readU64 (quota + ABI.accDataOffset) ≠ 0) :
    SolanaM.runEntry (initializeQuota quota authority budget perRequest) state =
      (Err.accountAlreadyInitialized, state) := by
  simp [initializeQuota, AccountView.requireSigner, AccountView.isSigner, AccountView.readDataU64,
    rawLoadU8, rawLoadU64, Bind.bind, Pure.pure, SolanaM.bind,
    SolanaM.require, SolanaM.pure, SolanaM.fail, SolanaM.runEntry, signed, initialized]

theorem initializeQuotaInstallsVersion (quota authority : AccountView) (budget perRequest : UInt64)
    (state result : SvmState) (accepted : initializeQuota quota authority budget perRequest state = .ok () result) :
    result.readU64 (AccountView.dataPtr quota) = 1 := by
  unfold initializeQuota at accepted
  simp only [bind_ok_iff] at accepted
  repeat rcases accepted with ⟨_, _, _, accepted⟩
  simp [AccountView.dataPtr]

private theorem initializeQuotaStep (quota authority : AccountView) (budget perRequest : UInt64)
    (state : SvmState) :
    let base := AccountView.dataPtr quota
    initializeQuota quota authority budget perRequest state =
      if state.readU8 (quota + ABI.accIsSignerOffset) = 0 then .err Err.missingRequiredSignature state
      else if state.readU64 base ≠ 0 then .err Err.accountAlreadyInitialized state
      else if perRequest != 0 && perRequest <= budget then
        match pubkeyCopy (base + authorityOffset) (AccountView.keyPtr authority) state with
        | .ok _ copied =>
          let limits := (copied.writeU64 (base + budgetOffset) budget).writeU64 (base + perRequestOffset) perRequest
          let counters := (limits.writeU64 (base + reservedOffset) 0).writeU64 (base + sequenceOffset) 1
          .ok () (counters.writeU64 (base + 0) 1)
        | .err code next => .err code next
      else .err Err.invalidArgument state := by
  simp only [initializeQuota, AccountView.requireSigner, AccountView.isSigner, AccountView.readDataU64,
    AccountView.writeDataU64, AccountView.dataPtr, rawLoadU8, rawLoadU64, rawStoreU64, Bind.bind, Pure.pure,
    SolanaM.bind, SolanaM.require, SolanaM.pure, UInt64.add_assoc, UInt64.add_zero]
  by_cases unsigned : state.readU8 (quota + ABI.accIsSignerOffset) = 0
  · simp [unsigned, SolanaM.fail]
  by_cases fresh : state.readU64 (quota + ABI.accDataOffset) = 0
  · by_cases valid : (perRequest != 0 && perRequest <= budget) = true
    · simp [unsigned, fresh, valid, SolanaM.pure]
      cases pubkeyCopy (quota + (ABI.accDataOffset + authorityOffset)) (AccountView.keyPtr authority) state <;> rfl
    · simp [unsigned, fresh, valid, SolanaM.pure, SolanaM.fail]
  · simp [unsigned, fresh, SolanaM.pure, SolanaM.fail]

/-- Rejected initialization leaves the entire SVM state unchanged. -/
theorem initializeQuotaFailureUnchanged (quota authority : AccountView) (budget perRequest : UInt64)
    (state : SvmState) (failed : (SolanaM.runEntry (initializeQuota quota authority budget perRequest) state).1 ≠ 0) :
    (SolanaM.runEntry (initializeQuota quota authority budget perRequest) state).2 = state := by
  have step := initializeQuotaStep quota authority budget perRequest state
  by_cases unsigned : state.readU8 (quota + ABI.accIsSignerOffset) = 0
  · simp [SolanaM.runEntry, step, unsigned]
  by_cases fresh : state.readU64 (AccountView.dataPtr quota) = 0
  · by_cases valid : (perRequest != 0 && perRequest <= budget) = true
    · simp [SolanaM.runEntry, step, unsigned, fresh, valid, pubkeyCopy, rawLoadU64, rawStoreU64,
        Bind.bind, SolanaM.bind] at failed
    · simp [SolanaM.runEntry, step, unsigned, fresh, valid]
  · simp [SolanaM.runEntry, step, unsigned, fresh]

/-- On a valid quota span disjoint from the authority key, successful initialization installs
    every quota field, including the authority account's full pre-state key. The entrypoint
    checks the authority signature separately. -/
theorem initializeQuotaInstallsFields (quota authority : AccountView) (budget perRequest : UInt64)
    (state result : SvmState) (quotaFits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (keyFits : (AccountView.keyPtr authority).toNat + 32 ≤ 2 ^ 64)
    (keyDisjoint : spansDisjoint (AccountView.dataPtr quota) 72 (AccountView.keyPtr authority) 32)
    (accepted : initializeQuota quota authority budget perRequest state = .ok () result) :
    let base := AccountView.dataPtr quota
    0 < perRequest ∧ perRequest ≤ budget ∧
      result.readU64 base = 1 ∧
      readPubkey result (base + authorityOffset) = readPubkey state (AccountView.keyPtr authority) ∧
      result.readU64 (base + budgetOffset) = budget ∧
      result.readU64 (base + perRequestOffset) = perRequest ∧
      result.readU64 (base + reservedOffset) = 0 ∧
      result.readU64 (base + sequenceOffset) = 1 := by
  let base := AccountView.dataPtr quota
  let key := AccountView.keyPtr authority
  change base.toNat + 72 ≤ 2 ^ 64 at quotaFits
  have authorityPos : (base + authorityOffset).toNat = base.toNat + 8 :=
    u64_add_toNat_noWrap (by change base.toNat + 8 < 2 ^ 64; omega)
  have authorityFits : (base + authorityOffset).toNat + 32 ≤ 2 ^ 64 := by omega
  have disjoint : spansDisjoint (base + authorityOffset) 32 key 32 := by
    change base.toNat + 72 ≤ key.toNat ∨ key.toNat + 32 ≤ base.toNat at keyDisjoint
    change (base + authorityOffset).toNat + 32 ≤ key.toNat ∨ key.toNat + 32 ≤ (base + authorityOffset).toNat
    omega
  let copied := writePubkey state (base + authorityOffset) (readPubkey state key)
  have copyAuthority : pubkeyCopy (AccountView.dataPtr quota + authorityOffset)
      (AccountView.keyPtr authority) state = .ok () copied :=
    (pubkeyCopy_ok_iff _ _ _ _ disjoint authorityFits keyFits).mpr rfl
  have step := initializeQuotaStep quota authority budget perRequest state
  rw [step] at accepted
  dsimp only at accepted
  rw [copyAuthority] at accepted
  split at accepted
  · contradiction
  split at accepted
  · contradiction
  split at accepted
  · rename_i valid
    cases accepted
    have validCap : perRequest ≠ 0 ∧ perRequest ≤ budget := by simpa using valid
    have readField (s : SvmState) (readOff writeOff value : UInt64)
        (apart : FieldSpan.disjoint ⟨readOff, 8⟩ ⟨writeOff, 8⟩ = true)
        (readFits : readOff.toNat + 8 ≤ 72) (writeFits : writeOff.toNat + 8 ≤ 72) :
        (s.writeU64 (base + writeOff) value).readU64 (base + readOff) = s.readU64 (base + readOff) :=
      readU64_writeU64_field_disj s base readOff writeOff value apart (by omega) (by omega)
    have readAuthority (s : SvmState) (off value : UInt64)
        (apart : FieldSpan.disjoint ⟨authorityOffset, 32⟩ ⟨off, 8⟩ = true)
        (writeFits : off.toNat + 8 ≤ 72) :
        readPubkey (s.writeU64 (base + off) value) (base + authorityOffset) =
          readPubkey s (base + authorityOffset) :=
      readPubkey_writeU64_field_disj s base authorityOffset off value apart
        (by change base.toNat + 8 + 32 ≤ 2 ^ 64; omega) (by omega)
    refine ⟨UInt64.pos_iff_ne_zero.mpr validCap.1, validCap.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [UInt64.add_zero, SvmState.readU64_writeU64_same]
    · rw [readAuthority _ 0 _ (by decide) (by decide),
        readAuthority _ sequenceOffset _ (by decide) (by decide),
        readAuthority _ reservedOffset _ (by decide) (by decide),
        readAuthority _ perRequestOffset _ (by decide) (by decide),
        readAuthority _ budgetOffset _ (by decide) (by decide)]
      exact readPubkey_writePubkey_same _ _ _ authorityFits
    · rw [readField _ budgetOffset 0 _ (by decide) (by decide) (by decide),
        readField _ budgetOffset sequenceOffset _ (by decide) (by decide) (by decide),
        readField _ budgetOffset reservedOffset _ (by decide) (by decide) (by decide),
        readField _ budgetOffset perRequestOffset _ (by decide) (by decide) (by decide)]
      apply SvmState.readU64_writeU64_same
    · rw [readField _ perRequestOffset 0 _ (by decide) (by decide) (by decide),
        readField _ perRequestOffset sequenceOffset _ (by decide) (by decide) (by decide),
        readField _ perRequestOffset reservedOffset _ (by decide) (by decide) (by decide)]
      apply SvmState.readU64_writeU64_same
    · rw [readField _ reservedOffset 0 _ (by decide) (by decide) (by decide),
        readField _ reservedOffset sequenceOffset _ (by decide) (by decide) (by decide)]
      apply SvmState.readU64_writeU64_same
    · rw [readField _ sequenceOffset 0 _ (by decide) (by decide) (by decide)]
      apply SvmState.readU64_writeU64_same
  · contradiction

/-- Both signer paths reject an attempt to initialize an existing quota. -/
theorem initializeQuotaRejectsInitialized (quota authority : AccountView) (budget perRequest : UInt64)
    (state : SvmState) (initialized : state.readU64 (AccountView.dataPtr quota) ≠ 0) :
    let (code, after) := SolanaM.runEntry (initializeQuota quota authority budget perRequest) state
    code ≠ 0 ∧ after = state := by
  by_cases unsigned : state.readU8 (quota + ABI.accIsSignerOffset) = 0
  · simp [initializeQuota, AccountView.requireSigner, AccountView.isSigner, rawLoadU8,
      Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
      SolanaM.runEntry, unsigned, Err.missingRequiredSignature]
  · simp [initializeQuotaOnce _ _ _ _ _ unsigned initialized, Err.accountAlreadyInitialized]

theorem initializeQuotaCannotRepeat (quota authority laterAuthority : AccountView)
    (budget perRequest laterBudget laterCap : UInt64) (state result : SvmState)
    (accepted : initializeQuota quota authority budget perRequest state = .ok () result) :
    let (code, after) := SolanaM.runEntry (initializeQuota quota laterAuthority laterBudget laterCap) result
    code ≠ 0 ∧ after = result := by
  apply initializeQuotaRejectsInitialized
  rw [initializeQuotaInstallsVersion _ _ _ _ _ _ accepted]
  decide

end Foundra.SpendQuota
