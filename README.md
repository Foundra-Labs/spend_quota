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

## Program interface

Pass a writable, 72-byte quota account owned by the program, followed by a distinct signing authority account. Each instruction uses three little-endian `u64` values.

| Instruction | Values | Signers |
| --- | --- | --- |
| Initialize | `1`, budget, per-request cap | Quota and authority |
| Reserve | `2`, expected sequence, amount | Authority |

The quota account stores a version at offset 0, authority at offset 8, budget at offset 40, cap at offset 48, reserved amount at offset 56, and next sequence at offset 64. The sequence starts at 1. [The client](spend-client.mjs) prepares those instructions and decodes account state.

[The Lean source](FoundraSpendQuota.lean) proves that a stale sequence leaves state unchanged and that every successful reservation consumes the expected sequence, advances it, adds the exact amount without overflow, and stays within both caps. A writable quota account serializes concurrent reservations to the same budget. Independent teams can use separate quotas.

The program is currently validated in a local Solana VM. An application integrating it with x402 would need to map purchase IDs to quota sequences and require a finalized reservation before paying. The signing authority and the payer integration still govern what is actually paid.
