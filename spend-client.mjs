import { AccountRole, getAddressDecoder } from '@solana/kit';

export const SPEND_QUOTA_ACCOUNT_SIZE = 72;

function encodeInstruction(opcode, first, second) {
  const data = Buffer.alloc(24);
  data.writeBigUInt64LE(opcode, 0);
  data.writeBigUInt64LE(first, 8);
  data.writeBigUInt64LE(second, 16);
  return data;
}

export function initializeQuotaInstruction(programAddress, quota, authority, budget, perRequest) {
  return {
    programAddress,
    accounts: [
      { address: quota.address, role: AccountRole.WRITABLE_SIGNER, signer: quota },
      { address: authority.address, role: AccountRole.READONLY_SIGNER, signer: authority },
    ],
    data: encodeInstruction(1n, budget, perRequest),
  };
}

export function reserveQuotaInstruction(programAddress, quotaAddress, authority, sequence, amount) {
  return {
    programAddress,
    accounts: [
      { address: quotaAddress, role: AccountRole.WRITABLE },
      { address: authority.address, role: AccountRole.READONLY_SIGNER, signer: authority },
    ],
    data: encodeInstruction(2n, sequence, amount),
  };
}

export function decodeQuotaAccount(data) {
  const bytes = Buffer.from(data);
  if (bytes.length !== SPEND_QUOTA_ACCOUNT_SIZE || bytes.readBigUInt64LE(0) !== 1n) {
    throw new Error('Expected an initialized Foundra quota account.');
  }
  return {
    authority: getAddressDecoder().decode(bytes.subarray(8, 40)),
    budget: bytes.readBigUInt64LE(40),
    perRequest: bytes.readBigUInt64LE(48),
    reserved: bytes.readBigUInt64LE(56),
    nextSequence: bytes.readBigUInt64LE(64),
  };
}
