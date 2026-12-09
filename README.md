# Foundra Spend Quota

Spend Quota is a Lean 4 Solana prototype for creating an agent’s budget and recording reservations made by its signing authority. Each quota has a lifetime budget, a per-request cap, and an ordered sequence. The program records reservations in integer units defined by the calling application. It holds no funds and has no payment instruction.

## Build and try it

Install [Lean through elan](https://lean-lang.org/install/) and Node.js 24 or newer.

```sh
npm ci
npm run build
npm test
```

The build checks the Lean proofs and compiles `build/spend-quota.so` with [lean-svm](https://github.com/aeyakovenko/lean-svm) in `--certify` mode. The LiteSVM test runs the binary and checks acceptance at the cap plus rejection of replayed and skipped sequences, wrong signers, invalid amounts, overspend, and overflow.

## Verify a CI build

Download `spend-quota-build-<attempt>` from a successful [Verify Spend Quota run](https://github.com/Foundra-Labs/spend_quota/actions/workflows/verify.yml) on `main` and extract it into `spend-quota-build`. Then check the Lean build logs and the certified program bytes.

```sh
curl -fsSLo lean-ci.mjs https://raw.githubusercontent.com/Foundra-Labs/lean-directory/d1b6b96622298557f6ee106222729da8e6aa2711/scripts/lean-ci.mjs
node lean-ci.mjs verify spend-quota-build
(cd spend-quota-build && sha256sum --check SHA256SUMS)
```

The receipt records the source commit, the toolchain and dependency pin hashes, and the `lake build` result. Compare its `git.head` with the commit shown in the GitHub run. Certification and LiteSVM results are recorded in separate job steps.

## Program interface

Pass a writable, 72-byte quota account owned by the program, followed by a distinct signing authority account. Each instruction uses three little-endian `u64` values.

| Instruction | Values | Signers |
| --- | --- | --- |
| Initialize | `1`, budget, per-request cap | Quota and authority |
| Reserve | `2`, expected sequence, amount | Authority |

The quota account stores a version at offset 0, authority at offset 8, budget at offset 40, cap at offset 48, reserved amount at offset 56, and next sequence at offset 64. The sequence starts at 1. [The client](spend-client.mjs) prepares those instructions and decodes account state.

[The Lean proofs](FoundraSpendQuota.lean) show that `reserveQuota`, on a valid account buffer, adds the requested amount exactly, stays within budget, advances the sequence by one without overflow, and preserves the budget and cap. Rejected reservations leave state unchanged. A stale sequence is rejected, and a successfully initialized quota cannot be reinitialized. A writable quota account serializes competing reservations against the same budget.

On valid, non-overlapping memory spans, a successful `initializeQuota` copies the full supplied authority key, stores the requested budget and cap, and requires the cap to be positive and within the budget. It sets reserved to zero, the next sequence to one, and the version to one. Rejected initialization leaves the modeled state unchanged. The entrypoint checks the authority signature before dispatch. The LiteSVM smoke test checks the initialized fields before any reservation and rejects initialization when either required signature is missing.

For any finite sequence of `reserveQuota` calls on the same account, `reserveQuotaTraceAccounting` proves that the reserved total grows by the sum of accepted amounts and the sequence advances by the number accepted. If the starting total is within budget, every prefix stays within the original budget and both limits are preserved. `reserveQuotaCannotReplayAfterTrace` proves that an accepted sequence remains stale after any number of intervening reservation attempts.

The program is currently validated in a local Solana VM. An application integrating it with x402 would need to map purchase IDs to quota sequences and require a finalized reservation before paying. The signing authority and the payer integration still govern what is actually paid.

## Contribute

Open an issue to share a reproducibility result or propose a focused change in a pull request from your fork. Include the release tag or commit, the command you ran, and the expected and observed results. Run the [build and test commands](#build-and-try-it) for the affected release. Use LiteSVM test accounts and synthetic reservations in examples. Maintainers review pull requests and handle releases.

Send vulnerability reports through the [security policy](SECURITY.md).
