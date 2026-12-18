import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  have hs : (addLiq p a0 a1).2 ≤ (addLiq p a0 a1).1.shares := by
    unfold addLiq
    split <;> simp
  obtain ⟨h0, h1⟩ := removeLiq_le_reserves (addLiq p a0 a1).1 _ hs
  have hr0 : (addLiq p a0 a1).1.r0 = p.r0 + a0 := by unfold addLiq; split <;> rfl
  have hr1 : (addLiq p a0 a1).1.r1 = p.r1 + a1 := by unfold addLiq; split <;> rfl
  by_cases he : p.shares = 0
  · obtain ⟨hz0, hz1⟩ := hempty he
    exact ⟨by simpa [hr0, hz0] using h0, by simpa [hr1, hz1] using h1⟩
  · simp only [addLiq, ite_eq_right he, removeLiq]
    let q := min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1)
    change min q (p.shares + q) * (p.r0 + a0) / (p.shares + q) ≤ a0 ∧
      min q (p.shares + q) * (p.r1 + a1) / (p.shares + q) ≤ a1
    rw [Nat.min_eq_left (Nat.le_add_left q p.shares)]
    constructor
    · have hbound : q * p.r0 ≤ a0 * p.shares := by
        exact Nat.le_trans
          (Nat.mul_le_mul_right p.r0 (Nat.min_le_left _ _)) (Nat.div_mul_le_self _ _)
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a0]
      exact Nat.add_le_add_right hbound _
    · have hbound : q * p.r1 ≤ a1 * p.shares := by
        exact Nat.le_trans
          (Nat.mul_le_mul_right p.r1 (Nat.min_le_right _ _)) (Nat.div_mul_le_self _ _)
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm p.shares a1]
      exact Nat.add_le_add_right hbound _
