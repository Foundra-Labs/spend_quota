import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { getCreateAccountInstruction } from '@solana-program/system';
import {
  AccountRole, appendTransactionMessageInstructions, createTransactionMessage, generateKeyPairSigner,
  lamports, pipe, setTransactionMessageFeePayerSigner, signTransactionMessageWithSigners,
} from '@solana/kit';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';
import {
  decodeQuotaAccount, initializeQuotaInstruction, reserveQuotaInstruction, SPEND_QUOTA_ACCOUNT_SIZE,
} from './spend-client.mjs';

const svm = new LiteSVM();
const [program, payer, authority, quota, boundaryQuota] = await Promise.all(
  Array.from({ length: 5 }, () => generateKeyPairSigner()),
);
const programBytes = readFileSync(new URL('./build/spend-quota.so', import.meta.url));
svm.addProgram(program.address, programBytes);
svm.airdrop(payer.address, lamports(2_000_000_000n));

async function send(...instructions) {
  const transaction = await pipe(
    createTransactionMessage({ version: 0 }),
    message => setTransactionMessageFeePayerSigner(payer, message),
    message => svm.setTransactionMessageLifetimeUsingLatestBlockhash(message),
    message => appendTransactionMessageInstructions(instructions, message),
    signTransactionMessageWithSigners,
  );
  return svm.sendTransaction(transaction);
}

async function accept(...instructions) {
  const result = await send(...instructions);
  assert.ok(!(result instanceof FailedTransactionMetadata), result.toString());
  return result;
}

let rejectedInstructions = 0;

async function reject(instruction, pattern) {
  const { address } = instruction.accounts[0];
  const before = Buffer.from(svm.getAccount(address).data);
  const result = await send(instruction);
  assert.ok(result instanceof FailedTransactionMetadata, 'Expected the quota program to reject the instruction.');
  assert.match(result.meta().logs().join('\n'), pattern);
  assert.deepEqual(Buffer.from(svm.getAccount(address).data), before);
  rejectedInstructions += 1;
}

const size = BigInt(SPEND_QUOTA_ACCOUNT_SIZE);
const create = newAccount => getCreateAccountInstruction({
  payer, newAccount, programAddress: program.address, space: size,
  lamports: svm.minimumBalanceForRentExemption(size),
});
const initialize = (account, budget, perRequest) =>
  initializeQuotaInstruction(program.address, account, authority, budget, perRequest);
const reserve = (sequence, amount, signer = authority, account = quota) =>
  reserveQuotaInstruction(program.address, account.address, signer, sequence, amount);

await accept(create(quota));
await reject(initialize(quota, 100n, 0n), /invalid program argument/i);
await reject(initialize(quota, 100n, 101n), /invalid program argument/i);
await reject(reserve(1n, 30n), /requires an initialized account/i);
const validInitialize = initialize(quota, 100n, 40n);
await reject({ ...validInitialize, accounts: [
  { address: quota.address, role: AccountRole.WRITABLE }, validInitialize.accounts[1],
] }, /missing required signature/i);
await reject({ ...validInitialize, accounts: [
  validInitialize.accounts[0], { address: authority.address, role: AccountRole.READONLY },
] }, /missing required signature/i);
await accept(validInitialize);
assert.deepEqual(decodeQuotaAccount(svm.getAccount(quota.address).data), {
  authority: authority.address, budget: 100n, perRequest: 40n, reserved: 0n, nextSequence: 1n,
});
await reject(initialize(quota, 100n, 39n), /requires an uninitialized account/i);

const first = await accept(reserve(1n, 40n));
await reject(reserve(1n, 39n), /custom program error: 0x1\b/i);
await reject(reserve(3n, 40n), /custom program error: 0x1\b/i);
await reject(reserve(2n, 0n), /custom program error: 0x2\b/i);
await reject(reserve(2n, 41n), /custom program error: 0x2\b/i);
await reject(reserve(2n, 40n, payer), /incorrect program id/i);
const unsigned = reserve(2n, 40n);
await reject({ ...unsigned, accounts: [unsigned.accounts[0], {
  address: authority.address, role: AccountRole.READONLY,
}] }, /missing required signature/i);
await accept(reserve(2n, 40n));
await accept(reserve(3n, 20n));
await reject(reserve(4n, 1n), /custom program error: 0x3\b/i);
assert.deepEqual(decodeQuotaAccount(svm.getAccount(quota.address).data), {
  authority: authority.address, budget: 100n, perRequest: 40n, reserved: 100n, nextSequence: 4n,
});

const maxU64 = (1n << 64n) - 1n;
await accept(create(boundaryQuota), initialize(boundaryQuota, maxU64, maxU64));
await accept(reserve(1n, maxU64, authority, boundaryQuota));
await reject(reserve(2n, 1n, authority, boundaryQuota), /arithmetic overflow/i);
assert.equal(decodeQuotaAccount(svm.getAccount(boundaryQuota.address).data).reserved, maxU64);

console.log(JSON.stringify({
  localVm: 'LiteSVM', binaryBytes: programBytes.length,
  reservationComputeUnits: Number(first.computeUnitsConsumed()),
  sequenceChecked: true, rejectedInstructions,
}, null, 2));
