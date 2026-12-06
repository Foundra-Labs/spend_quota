import LeanSVM.Input

set_option warningAsError true

open LeanSVM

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

end Foundra.SpendQuota
