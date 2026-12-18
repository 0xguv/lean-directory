import AmmMath.TickMath

open AmmMath.TickMath

/-- Use the published factors at consecutive indices, with bit zero included. -/
private def tickFactors : List Nat := BIT0_FACTOR :: FACTORS.map Prod.snd

private def indexedFactors (i : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | c :: cs => (i, c) :: indexedFactors (i + 1) cs

private def scanRatio (a : Nat) (cs : List Nat) (r : Nat) : Nat :=
  match cs with
  | [] => r
  | c :: cs => scanRatio (a / 2) cs (if a % 2 = 1 then mulShift r c else r)

private def allShifts (cs : List Nat) (r : Nat) : Nat :=
  match cs with
  | [] => r
  | c :: cs => allShifts cs (mulShift r c)

private theorem scan_agrees (a i r : Nat) (cs : List Nat) :
    applyBits a (indexedFactors i cs) r = scanRatio (a / 2 ^ i) cs r := by
  induction cs generalizing i r with
  | nil => rfl
  | cons c cs ih =>
    simp only [indexedFactors, applyBits, scanRatio]
    rw [ih]
    simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul, Nat.pow_succ]

private theorem ratio_scanned (a : Nat) :
    ratioAtAbsTick a = scanRatio a tickFactors Q64 := by
  have hshape : indexedFactors 0 tickFactors = (0, BIT0_FACTOR) :: FACTORS := rfl
  have hzero : mulShift Q64 BIT0_FACTOR = BIT0_FACTOR := rfl
  simpa [hshape, ratioAtAbsTick, applyBits, hzero] using
    (scan_agrees a 0 Q64 tickFactors)

private theorem shift_discards (r c : Nat) (hc : c ≤ Q64) : mulShift r c ≤ r := by
  unfold mulShift
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm Q64 r]
  exact Nat.mul_le_mul_left r hc

/-- A lower bound for a gap can be propagated through fixed-point flooring. -/
private theorem shift_gap (r d s c : Nat) (h : r + d ≤ s) :
    mulShift r c + mulShift d c ≤ mulShift s c := by
  unfold mulShift
  apply (Nat.le_div_iff_mul_le (by decide : 0 < Q64)).2
  rw [Nat.add_mul]
  apply Nat.le_trans (Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _))
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right c h

private theorem scan_gap (cs : List Nat) (hc : ∀ c ∈ cs, c ≤ Q64)
    (a r d s : Nat) (h : r + d ≤ s) :
    scanRatio a cs r + allShifts cs d ≤ scanRatio a cs s := by
  induction cs generalizing a r d s with
  | nil => exact h
  | cons c cs ih =>
    have hc' : ∀ x ∈ cs, x ≤ Q64 := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    simp only [scanRatio, allShifts]
    split
    · exact ih hc' _ _ _ _ (shift_gap r d s c h)
    · exact ih hc' _ _ _ _ (Nat.le_trans (Nat.add_le_add_left
        (shift_discards d c (hc c (List.mem_cons_self ..))) r) h)

/-- For each carry position, certify a positive residual gap after *every*
    remaining factor, which is the most that matching upper bits can shrink it. -/
private def checkCarry (cs : List Nat) (lo : Nat) : Bool :=
  match cs with
  | [] => true
  | c :: cs =>
    decide (0 < allShifts cs (lo - mulShift Q64 c)) && checkCarry cs (mulShift lo c)

private theorem carry_covers (cs : List Nat) (hc : ∀ c ∈ cs, c ≤ Q64)
    (a lo : Nat) (bound : a + 1 < 2 ^ cs.length)
    (certificate : checkCarry cs lo = true) :
    scanRatio (a + 1) cs Q64 < scanRatio a cs lo := by
  induction cs generalizing a lo with
  | nil => simp at bound
  | cons c cs ih =>
    have hc' : ∀ x ∈ cs, x ≤ Q64 := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    have ok : 0 < allShifts cs (lo - mulShift Q64 c) ∧
        checkCarry cs (mulShift lo c) = true := by
      simpa only [checkCarry, Bool.and_eq_true, decide_eq_true_eq] using certificate
    by_cases odd : a % 2 = 1
    · have succNotOdd : ¬ (a + 1) % 2 = 1 := by omega
      have half : (a + 1) / 2 = a / 2 + 1 := by omega
      have halfBound : a / 2 + 1 < 2 ^ cs.length := by
        simp only [List.length_cons, Nat.pow_succ] at bound
        omega
      simp only [scanRatio, odd, ite_true, succNotOdd, ite_false, half]
      exact ih hc' _ _ halfBound ok.2
    · have succOdd : (a + 1) % 2 = 1 := by omega
      have half : (a + 1) / 2 = a / 2 := by omega
      have lower : mulShift Q64 c ≤ lo := by
        by_cases hn : mulShift Q64 c ≤ lo
        · exact hn
        · have z : lo - mulShift Q64 c = 0 := by omega
          have zeros (xs : List Nat) : allShifts xs 0 = 0 := by
            induction xs with
            | nil => rfl
            | cons x xs ih => simpa [allShifts, mulShift] using ih
          rw [z, zeros] at ok
          omega
      have gap := scan_gap cs hc' (a / 2) (mulShift Q64 c) (lo - mulShift Q64 c) lo (by omega)
      simp only [scanRatio, odd, ite_false, succOdd, ite_true, half]
      omega

private theorem tickFactors_bound : ∀ c ∈ tickFactors, c ≤ Q64 := by
  decide

private theorem ratio_adjacent (a : Nat) (ha : a + 1 < 524288) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  rw [ratio_scanned, ratio_scanned]
  exact carry_covers tickFactors tickFactors_bound a Q64 ha (by rfl)

private theorem ratio_strict (a b : Nat) (hab : a < b) (hb : b < 524288) :
    ratioAtAbsTick b < ratioAtAbsTick a := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases he : a = b
    · subst a
      exact ratio_adjacent b hb
    · exact Nat.lt_trans (ratio_adjacent b hb) (ih (by omega) (by omega))

private theorem reciprocal_strict (x y : Nat) (hx : 0 < x) (hxy : x < y) (hy : y ≤ Q64) :
    U128_MAX / y < U128_MAX / x := by
  let k := U128_MAX / y
  have hky : Q64 - 1 ≤ k := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < y)).2
    exact Nat.le_trans (Nat.mul_le_mul_left _ hy) (by decide)
  have hxk : x ≤ k := by omega
  apply (Nat.le_div_iff_mul_le hx).2
  change (k + 1) * x ≤ U128_MAX
  calc
    (k + 1) * x = k * x + x := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ k * x + k := Nat.add_le_add_left hxk _
    _ = k * (x + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ k * y := Nat.mul_le_mul_left _ hxy
    _ ≤ U128_MAX := Nat.div_mul_le_self _ _

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  have lo : -443636 ≤ t := hlo
  have hi : t' ≤ 443636 := hhi
  have ht0 : ratioAtAbsTick 0 = Q64 := rfl
  by_cases tpos : 0 < t
  · have t'pos : 0 < t' := by omega
    have w := sqrt_price_at_tick_well_defined t
    have w' := sqrt_price_at_tick_well_defined t'
    have e := Int.ofNat_natAbs_of_nonneg (a := t) (by omega)
    have e' := Int.ofNat_natAbs_of_nonneg (a := t') (by omega)
    have dr := ratio_strict t.natAbs t'.natAbs (by omega) (by omega)
    simpa only [sqrtPriceAtTick, tpos, t'pos, ite_true] using
      reciprocal_strict _ _ w'.1 dr w.2.1
  · by_cases t'pos : 0 < t'
    · have e := Int.ofNat_natAbs_of_nonneg (a := t') (by omega)
      have w := sqrt_price_at_tick_well_defined t
      have w' := sqrt_price_at_tick_well_defined t'
      have dr : ratioAtAbsTick t'.natAbs < Q64 := by
        rw [← ht0]
        exact ratio_strict 0 t'.natAbs (by omega) (by omega)
      have inv : Q64 + 1 ≤ U128_MAX / ratioAtAbsTick t'.natAbs := by
        apply (Nat.le_div_iff_mul_le w'.1).2
        exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : ratioAtAbsTick t'.natAbs ≤ Q64 - 1))
          (by decide)
      have htval := w.2.2.2.1 (by omega)
      have ht'val : sqrtPriceAtTick t' = U128_MAX / ratioAtAbsTick t'.natAbs :=
        ite_eq_left t'pos
      rw [ht'val]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le htval) inv
    · have e := Int.ofNat_natAbs_of_nonpos (a := t) (by omega)
      have e' := Int.ofNat_natAbs_of_nonpos (a := t') (by omega)
      simpa [sqrtPriceAtTick, tpos, t'pos] using
        ratio_strict t'.natAbs t.natAbs (by omega) (by omega)
