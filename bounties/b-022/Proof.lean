import Geppetto

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
open LeanSVM


open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  obtain ⟨wt, wr, add⟩ := Geppetto.Verify.close_requires_writable_and_no_overflow _ _ _ _ h
  have ok1 := (Geppetto.Verify.requireWritable_ok_iff target Geppetto.ProgramError.invalidAccountData s s).mpr ⟨rfl,wt⟩
  have ok2 := (Geppetto.Verify.requireWritable_ok_iff recipient Geppetto.ProgramError.invalidAccountData s s).mpr ⟨rfl,wr⟩
  let q := decide (LeanSVM.Verify.readPubkey s (LeanSVM.AccountView.keyPtr target) = LeanSVM.Verify.readPubkey s (LeanSVM.AccountView.keyPtr recipient))
  have ok3 := (LeanSVM.Verify.pubkeyEq_ok_iff (LeanSVM.AccountView.keyPtr target) (LeanSVM.AccountView.keyPtr recipient) q s s).mpr ⟨rfl,rfl⟩
  have ok4 := (LeanSVM.Verify.checkedAdd64_ok_iff (s.readU64 (recipient + ABI.accLamportsOffset)) (s.readU64 (target + ABI.accLamportsOffset)) _ s s).mpr ⟨add,rfl,by rw [UInt64.toNat_add, Nat.mod_eq_of_lt add],rfl⟩
  unfold Geppetto.AccountView.close at h
  simp only [Bind.bind, SolanaM.bind, ok1, ok2, ok3, LeanSVM.AccountView.lamports, rawLoadU64, ok4] at h
  cases he : q <;> simp [he,SolanaM.require,SolanaM.fail,SolanaM.pure,LeanSVM.AccountView.setLamports,rawStoreU64,LeanSVM.AccountView.dataLen,rawLoadU64] at h
  rw [ok4] at h
  dsimp only at h
  split at h <;> simp only [rawStoreU64, SolanaM.bind, SvmStep.ok.injEq, true_and] at h <;> subst s'
  all_goals
    clear wt wr add ok1 ok2 ok3 ok4 he q
    generalize recipient + ABI.accLamportsOffset = r at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp (disch := (simp [ABI.accOwnerOffset, ABI.accDataOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at * <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega)) only [SvmState.readU64_writeU64_same, SvmState.readU64_writeU64_disjoint]
    · simp (disch := (simp [ABI.accOwnerOffset, ABI.accDataOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at * <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega)) only [SvmState.readU64_writeU64_same, SvmState.readU64_writeU64_disjoint]
    · simp (disch := (simp [ABI.accOwnerOffset, ABI.accDataOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at * <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega)) only [SvmState.readU64_writeU64_same, SvmState.readU64_writeU64_disjoint]
    · intro k hk
      by_cases h8 : k < 8
      ·
        rw [SvmState.mem_writeU64_outside _ _ _ _ (by (simp [ABI.accOwnerOffset, ABI.accDataOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at * <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega)) (by (simp [ABI.accOwnerOffset, ABI.accDataOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at * <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega))]
        rw [SvmState.mem_writeU64_outside _ _ _ _ (by (simp [ABI.accOwnerOffset, ABI.accDataOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at * <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega)) (by (simp [ABI.accOwnerOffset, ABI.accDataOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at * <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega))]
        rw [SvmState.mem_writeU64_outside _ _ _ _ (by (simp [ABI.accOwnerOffset, ABI.accDataOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at * <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega)) (by (simp [ABI.accOwnerOffset, ABI.accDataOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at * <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega))]
        apply CPI.mem_writeU64_zero_inside <;> (simp [ABI.accOwnerOffset, ABI.accDataOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at * <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega)
      by_cases h16 : k < 16
      ·
        rw [SvmState.mem_writeU64_outside _ _ _ _ (by (simp [ABI.accOwnerOffset, ABI.accDataOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at * <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega)) (by (simp [ABI.accOwnerOffset, ABI.accDataOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at * <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega))]
        rw [SvmState.mem_writeU64_outside _ _ _ _ (by (simp [ABI.accOwnerOffset, ABI.accDataOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at * <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega)) (by (simp [ABI.accOwnerOffset, ABI.accDataOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at * <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega))]
        apply CPI.mem_writeU64_zero_inside <;> (simp [ABI.accOwnerOffset, ABI.accDataOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at * <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega)
      by_cases h24 : k < 24
      ·
        rw [SvmState.mem_writeU64_outside _ _ _ _ (by (simp [ABI.accOwnerOffset, ABI.accDataOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at * <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega)) (by (simp [ABI.accOwnerOffset, ABI.accDataOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at * <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega))]
        apply CPI.mem_writeU64_zero_inside <;> (simp [ABI.accOwnerOffset, ABI.accDataOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at * <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega)
      · apply CPI.mem_writeU64_zero_inside <;> (simp [ABI.accOwnerOffset, ABI.accDataOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at * <;> (try simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega)
