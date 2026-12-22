import EverettianProbability.OrdinalBorn.Doubling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
**FR.** Rotation complète : deux blocs orthogonaux de rangs `M` et `M + 24 h`
sont strictement comparés, avec un excédent relatif `24 h / M` arbitrairement petit.

**EN.** Full rotation: two orthogonal blocks of ranks `M` and `M + 24 h` are
strictly compared, with an arbitrarily small relative excess `24 h / M`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open scoped InnerProductSpace
open Matrix

namespace EverettianProbability.OrdinalBorn

variable {ι H : Type*} [DecidableEq ι] [Infinite ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N : RegisterNet ι H} {le : Rel N}

theorem claim_all (pr : Principles N le) (n : ℕ) :
    Claim le (1 - (1 / 4) / 2 ^ n) (4 * 2 ^ n) := by
  induction n with
  | zero =>
    have h := claim_seed pr
    rwa [show (1 : ℝ) - 1 / 4 / 2 ^ 0 = 3 / 4 by norm_num, show 4 * 2 ^ 0 = 4 by norm_num]
  | succ n ih =>
    have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have := claim_double (q := 2 ^ n) pr (x := (1 / 4) / 2 ^ n) (by positivity)
      (by rw [div_lt_one (by positivity)]; linarith) (by positivity) ih
    have e1 : (1 : ℝ) - (1 / 4) / 2 ^ n / 2 = 1 - (1 / 4) / 2 ^ (n + 1) := by
      rw [pow_succ]; field_simp
    have e2 : 8 * 2 ^ n = 4 * 2 ^ (n + 1) := by rw [pow_succ]; ring
    rwa [e1, e2] at this

/-- **FR.** Chemin de droites dans un plan complexe, à pas de recouvrement constant.
**EN.** Path of lines in a complex plane with constant overlap. -/
theorem exists_path (m : ℕ) : ∃ u v : ℕ → ℂ,
    (∀ k, star (u k) * u k + star (v k) * v k = 1) ∧
    (∀ k, (star (u k) * u (k + 1) + star (v k) * v (k + 1)) *
      (star (u (k + 1)) * u k + star (v (k + 1)) * v k) = ((1 - (1 / 4) / 2 ^ (2 * m) : ℝ) : ℂ)) ∧
    u 0 = 1 ∧ v 0 = 0 ∧ u (4 * 2 ^ m) = 0 ∧ star (v (4 * 2 ^ m)) * v (4 * 2 ^ m) = 1 := by
  set c : ℝ := 1 - (1 / 4) / 2 ^ (2 * m) with hc
  let y : ℝ := Real.pi / (8 * 2 ^ m)
  have hp : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have y0 : 0 < y := div_pos Real.pi_pos (by positivity)
  have ysmall : y ≤ 1 / 2 / 2 ^ m := by
    simp only [y]; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := Real.pi_le_four
    nlinarith [Real.pi_pos]
  have s0 : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi y0.le (by
    have : (1 : ℝ) / 2 / 2 ^ m ≤ 1 := by
      rw [div_div, div_le_one (by positivity)]; linarith
    linarith [Real.two_le_pi])
  have ssq : Real.sin y ^ 2 ≤ (1 / 4) / 2 ^ (2 * m) := by
    have h1 : Real.sin y ≤ 1 / 2 / 2 ^ m := (Real.sin_le y0.le).trans ysmall
    calc Real.sin y ^ 2 ≤ (1 / 2 / 2 ^ m) ^ 2 := pow_le_pow_left₀ s0 h1 2
      _ = _ := by rw [div_pow, div_pow, ← pow_mul, mul_comm m 2]; norm_num
  have q1 : (1 / 4 : ℝ) / 2 ^ (2 * m) ≤ 1 / 4 :=
    div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have cs := Real.sin_sq_add_cos_sq y
  have den : 0 < Real.cos y ^ 2 - Real.sin y ^ 2 := by nlinarith
  let z2 : ℝ := (c - Real.sin y ^ 2) / (Real.cos y ^ 2 - Real.sin y ^ 2)
  have z0 : 0 ≤ z2 := div_nonneg (by rw [hc]; linarith) den.le
  have z1 : z2 ≤ 1 := by rw [div_le_one den, hc]; linarith
  have zeq : z2 * Real.cos y ^ 2 + (1 - z2) * Real.sin y ^ 2 = c := by
    have : z2 * (Real.cos y ^ 2 - Real.sin y ^ 2) = c - Real.sin y ^ 2 := div_mul_cancel₀ _ den.ne'
    linear_combination this
  let z : ℝ := √z2
  let w : ℝ := √(1 - z2)
  have zz' : z ^ 2 = z2 := Real.sq_sqrt z0
  have ww' : w ^ 2 = 1 - z2 := Real.sq_sqrt (by linarith)
  let a : ℕ → ℝ := fun k => k * y
  have dbl : ∀ k : ℕ, a (k + 1) = a k + y := fun k => by simp only [a]; push_cast; ring
  let u : ℕ → ℂ := fun k => if k % 2 = 0 then (Real.cos (a k) : ℂ)
    else z * Real.cos (a k) - Complex.I * w * Real.sin (a k)
  let v : ℕ → ℂ := fun k => if k % 2 = 0 then (Real.sin (a k) : ℂ)
    else z * Real.sin (a k) + Complex.I * w * Real.cos (a k)
  have str : ∀ r : ℝ, star (r : ℂ) = r := fun r => Complex.conj_ofReal r
  have stI : star Complex.I = -Complex.I := Complex.conj_I
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have CS : ∀ t : ℝ, (Real.sin t : ℂ) ^ 2 + (Real.cos t : ℂ) ^ 2 = 1 := fun t => by
    exact_mod_cast Real.sin_sq_add_cos_sq t
  have ZW : (z : ℂ) ^ 2 + (w : ℂ) ^ 2 = 1 := by
    have : z ^ 2 + w ^ 2 = 1 := by rw [zz', ww']; ring
    exact_mod_cast this
  have ZC : (z : ℂ) ^ 2 * (Real.cos y : ℂ) ^ 2 + (w : ℂ) ^ 2 * (Real.sin y : ℂ) ^ 2 = (c : ℂ) := by
    have : z ^ 2 * Real.cos y ^ 2 + w ^ 2 * Real.sin y ^ 2 = c := by rw [zz', ww']; exact zeq
    exact_mod_cast this
  refine ⟨u, v, fun k => ?_, fun k => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [u, v]
    split_ifs
    · rw [str, str]; linear_combination CS (a k)
    · simp only [star_sub, star_add, star_mul', str, stI]
      linear_combination ((z : ℂ) ^ 2 + (w : ℂ) ^ 2) * CS (a k) + ZW -
        (w : ℂ) ^ 2 * ((Real.sin (a k) : ℂ) ^ 2 + (Real.cos (a k) : ℂ) ^ 2) * I2
  · have sa : (Real.sin (a (k + 1)) : ℂ) = Real.sin (a k) * Real.cos y + Real.cos (a k) * Real.sin y := by
      rw [dbl, Real.sin_add]; push_cast; ring
    have ca : (Real.cos (a (k + 1)) : ℂ) = Real.cos (a k) * Real.cos y - Real.sin (a k) * Real.sin y := by
      rw [dbl, Real.cos_add]; push_cast; ring
    have T := CS (a k)
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · have e' : (k + 1) % 2 ≠ 0 := by omega
      simp only [u, v, e, e', if_true, if_false, star_sub, star_add, star_mul', str, stI, sa, ca]
      have g1 : (Real.cos (a k) : ℂ) * (z * (Real.cos (a k) * Real.cos y - Real.sin (a k) * Real.sin y) -
          Complex.I * w * (Real.sin (a k) * Real.cos y + Real.cos (a k) * Real.sin y)) +
          Real.sin (a k) * (z * (Real.sin (a k) * Real.cos y + Real.cos (a k) * Real.sin y) +
          Complex.I * w * (Real.cos (a k) * Real.cos y - Real.sin (a k) * Real.sin y)) =
          z * Real.cos y - Complex.I * w * Real.sin y := by
        linear_combination ((z : ℂ) * Real.cos y - Complex.I * w * Real.sin y) * T
      have g2 : (z * (Real.cos (a k) * Real.cos y - Real.sin (a k) * Real.sin y) -
          -Complex.I * w * (Real.sin (a k) * Real.cos y + Real.cos (a k) * Real.sin y)) *
          (Real.cos (a k) : ℂ) + (z * (Real.sin (a k) * Real.cos y + Real.cos (a k) * Real.sin y) +
          -Complex.I * w * (Real.cos (a k) * Real.cos y - Real.sin (a k) * Real.sin y)) *
          Real.sin (a k) = z * Real.cos y + Complex.I * w * Real.sin y := by
        linear_combination ((z : ℂ) * Real.cos y + Complex.I * w * Real.sin y) * T
      rw [g1, g2]
      linear_combination ZC - (w : ℂ) ^ 2 * (Real.sin y : ℂ) ^ 2 * I2
    · have e0 : k % 2 ≠ 0 := by omega
      have e' : (k + 1) % 2 = 0 := by omega
      simp only [u, v, e0, e', if_true, if_false, star_sub, star_add, star_mul', str, stI, sa, ca]
      have g1 : (z * Real.cos (a k) - -Complex.I * w * Real.sin (a k)) *
          ((Real.cos (a k) : ℂ) * Real.cos y - Real.sin (a k) * Real.sin y) +
          (z * Real.sin (a k) + -Complex.I * w * Real.cos (a k)) *
          (Real.sin (a k) * Real.cos y + Real.cos (a k) * Real.sin y) =
          z * Real.cos y - Complex.I * w * Real.sin y := by
        linear_combination ((z : ℂ) * Real.cos y - Complex.I * w * Real.sin y) * T
      have g2 : ((Real.cos (a k) : ℂ) * Real.cos y - Real.sin (a k) * Real.sin y) *
          (z * Real.cos (a k) - Complex.I * w * Real.sin (a k)) +
          (Real.sin (a k) * Real.cos y + Real.cos (a k) * Real.sin y) *
          (z * Real.sin (a k) + Complex.I * w * Real.cos (a k)) =
          z * Real.cos y + Complex.I * w * Real.sin y := by
        linear_combination ((z : ℂ) * Real.cos y + Complex.I * w * Real.sin y) * T
      rw [g1, g2]
      linear_combination ZC - (w : ℂ) ^ 2 * (Real.sin y : ℂ) ^ 2 * I2
  · simp [u, a]
  · simp [v, a]
  · have e : (4 * 2 ^ m) % 2 = 0 := by omega
    have : a (4 * 2 ^ m) = Real.pi / 2 := by
      simp only [a, y]; push_cast; field_simp; norm_num
    simp only [u, e, if_true, this, Real.cos_pi_div_two, Complex.ofReal_zero]
  · have e : (4 * 2 ^ m) % 2 = 0 := by omega
    have : a (4 * 2 ^ m) = Real.pi / 2 := by
      simp only [a, y]; push_cast; field_simp; norm_num
    simp only [v, e, if_true, this, Real.sin_pi_div_two, Complex.ofReal_one, star_one, mul_one]

/-- **FR.** Deux blocs orthogonaux. **EN.** Two orthogonal blocks. -/
theorem orth_blocks (pr : Principles N le) (m : ℕ) {K : Type} [Fintype K] [DecidableEq K]
    {P R : Matrix K K ℂ} (hP : IsPr P) (hR : IsPr R) (hRP : R * P = 0)
    (tP : P.trace = (4 * 2 ^ (2 * m) : ℕ))
    (tR : R.trace = (4 * 2 ^ (2 * m) + 4 * 2 ^ m * 24 : ℕ)) : UL le P R := by
  set M := 4 * 2 ^ (2 * m) with hM
  set h := 4 * 2 ^ m with hh
  obtain ⟨u, v, uv, ov, u0, v0, uh, vh⟩ := exists_path m
  obtain ⟨a, aa, eP⟩ := exists_factor' hP tP
  obtain ⟨f, ff', eR⟩ := exists_factor' hR tR
  let E : Fin M ⊕ (Fin h × Fin 24) ≃ Fin (M + h * 24) :=
    (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
  let b : Matrix K (Fin M) ℂ := fun k i => f k (E (Sum.inl i))
  let d : ℕ → Matrix K (Fin 24) ℂ := fun j k i => if hj : j < h then f k (E (Sum.inr (⟨j, hj⟩, i))) else 0
  have fo : ∀ s t, ∑ k, star (f k (E s)) * f k (E t) = if s = t then 1 else 0 := fun s t => by
    have := congrFun (congrFun ff' (E s)) (E t)
    simpa only [Matrix.mul_apply, conjTranspose_apply, one_apply, EmbeddingLike.apply_eq_iff_eq]
      using this
  have bb : bᴴ * b = 1 := by
    ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, b, fo, one_apply, Sum.inl.injEq]
  have dd : ∀ j, j < h → (d j)ᴴ * d j = 1 := fun j hj => by
    ext i i'
    simp only [Matrix.mul_apply, conjTranspose_apply, d, hj, dif_pos, fo, one_apply, Sum.inr.injEq,
      Prod.mk.injEq, true_and]
  have ddz : ∀ j j', j ≠ j' → (d j)ᴴ * d j' = 0 := fun j j' hjj => by
    ext i i'
    simp only [Matrix.mul_apply, conjTranspose_apply, d, Matrix.zero_apply]
    by_cases h1 : j < h
    · by_cases h2 : j' < h
      · simp only [h1, h2, dif_pos, fo, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, hjj, false_and,
          if_false]
      · simp [h2]
    · simp [h1]
  have bd : ∀ j, bᴴ * d j = 0 := fun j => by
    ext i i'
    simp only [Matrix.mul_apply, conjTranspose_apply, d, b, Matrix.zero_apply]
    by_cases h1 : j < h
    · simp only [h1, dif_pos, fo, reduceCtorEq, if_false]
    · simp [h1]
  have Ra : R * a = 0 := by
    have : a = P * a := by rw [← eP, Matrix.mul_assoc, aa, Matrix.mul_one]
    rw [this, ← Matrix.mul_assoc, hRP, Matrix.zero_mul]
  have fa : fᴴ * a = 0 := by
    calc fᴴ * a = (fᴴ * f) * (fᴴ * a) := by rw [ff', Matrix.one_mul]
      _ = fᴴ * (f * fᴴ * a) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [eR, Ra, Matrix.mul_zero]
  have fa' : ∀ s i, ∑ k, star (f k s) * a k i = 0 := fun s i => by
    have := congrFun (congrFun fa s) i
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.zero_apply] using this
  have ba : bᴴ * a = 0 := by
    ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, b, fa', Matrix.zero_apply]
  have da : ∀ j, (d j)ᴴ * a = 0 := fun j => by
    ext i i'
    simp only [Matrix.mul_apply, conjTranspose_apply, d, Matrix.zero_apply]
    by_cases h1 : j < h
    · simp only [h1, dif_pos, fa']
    · simp [h1]
  have swap : ∀ {p q : ℕ} {x : Matrix K (Fin p) ℂ} {y : Matrix K (Fin q) ℂ}, xᴴ * y = 0 →
      yᴴ * x = 0 := fun {p q x y} hxy => by
    have := congrArg conjTranspose hxy
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at this
  have ab := swap ba
  have db : ∀ j, (d j)ᴴ * b = 0 := fun j => swap (bd j)
  have fsum : R = b * bᴴ + ∑ j ∈ Finset.range h, d j * (d j)ᴴ := by
    rw [← eR]; ext k l
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.add_apply, Matrix.sum_apply]
    rw [← E.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [d, j.2, dif_pos, Fin.eta]
  let l : ℕ → Matrix K (Fin M) ℂ := fun k => u k • a + v k • b
  let D : ℕ → Matrix K K ℂ := fun k => ∑ j ∈ Finset.range k, d j * (d j)ᴴ
  have ll : ∀ k k', (l k)ᴴ * l k' = (star (u k) * u k' + star (v k) * v k') • 1 := fun k k' => by
    simp only [l, conjTranspose_add, conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, aa, ab, ba, bb, smul_smul, smul_zero, add_zero, zero_add]
    module
  have l1 : ∀ k, (l k)ᴴ * l k = 1 := fun k => by rw [ll, uv, one_smul]
  have dl : ∀ j k, (d j)ᴴ * l k = 0 := fun j k => by
    simp only [l, Matrix.mul_add, Matrix.mul_smul, da, db, smul_zero, add_zero]
  have ld : ∀ j k, (l k)ᴴ * d j = 0 := fun j k => swap (dl j k)
  have Dl : ∀ k k', D k * (l k' * (l k')ᴴ) = 0 := fun k k' => by
    simp only [D, Finset.sum_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (d j)ᴴ, dl, Matrix.zero_mul, Matrix.mul_zero]
  have Dd : ∀ k j, k ≤ j → D k * (d j * (d j)ᴴ) = 0 := fun k j hkj => by
    simp only [D, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (d i)ᴴ,
      ddz i j (by have := Finset.mem_range.1 hi; omega), Matrix.zero_mul, Matrix.mul_zero]
  have pD : ∀ k, k ≤ h → IsPr (D k) := fun k => by
    induction k with
    | zero => intro _; simp only [D, Finset.range_zero, Finset.sum_empty]
              exact ⟨conjTranspose_zero, Matrix.mul_zero _⟩
    | succ k ih =>
      intro hk
      have : D (k + 1) = D k + d k * (d k)ᴴ := Finset.sum_range_succ _ _
      rw [this]
      exact (ih (by omega)).add (isPr_vv (dd k (by omega))) (Dd k k le_rfl)
  let T : ℕ → Matrix K K ℂ := fun k => l k * (l k)ᴴ + D k
  have pT : ∀ k, k ≤ h → IsPr (T k) := fun k hk => by
    simp only [T]; rw [add_comm]; exact (pD k hk).add (isPr_vv (l1 k)) (Dl k k)
  have step : ∀ k, k < h → UL le (T k) (T (k + 1)) := fun k hk => by
    have pR : IsPr (l (k + 1) * (l (k + 1))ᴴ + d k * (d k)ᴴ) :=
      (isPr_vv (l1 (k + 1))).add (isPr_vv (dd k hk)) (by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (l (k + 1))ᴴ, ld, Matrix.zero_mul, Matrix.mul_zero])
    have := claim_all pr (2 * m) K (l k * (l k)ᴴ) (l (k + 1) * (l (k + 1))ᴴ + d k * (d k)ᴴ) (D k)
      (isPr_vv (l1 k)) pR (pD k hk.le) (Dl k k) (by rw [Matrix.mul_add, Dl, Dd k k le_rfl, add_zero])
      ?_ (trace_factor (l1 k)) ?_
    · have e : l (k + 1) * (l (k + 1))ᴴ + d k * (d k)ᴴ + D k = T (k + 1) := by
        simp only [T, D, Finset.sum_range_succ]; abel
      rwa [e] at this
    · have z1 : l k * (l k)ᴴ * (d k * (d k)ᴴ) = 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (l k)ᴴ, ld, Matrix.zero_mul, Matrix.mul_zero]
      rw [Matrix.mul_add, z1, add_zero]
      calc _ = l k * ((l k)ᴴ * l (k + 1) * ((l (k + 1))ᴴ * l k)) * (l k)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [ll, ll, Matrix.smul_mul, Matrix.one_mul, smul_smul, ov, Matrix.mul_smul,
              Matrix.mul_one, Matrix.smul_mul]
    · rw [trace_add, trace_factor (l1 (k + 1)), trace_factor (dd k hk), Nat.cast_add]
  have all : ∀ k, k < h → UL le (T 0) (T (k + 1)) := fun k => by
    induction k with
    | zero => exact step 0
    | succ k ih => intro hk; exact (ih (by omega)).trans pr (pT _ (by omega)) (step _ hk)
  have T0 : T 0 = P := by
    simp only [T, l, D, u0, v0, one_smul, zero_smul, add_zero, Finset.range_zero, Finset.sum_empty, eP]
  have Th : T h = R := by
    have : l h * (l h)ᴴ = b * bᴴ := by
      have uh' : u h = 0 := uh
      have vh' : star (v h) * v h = 1 := vh
      have e : l h = v h • b := by simp only [l]; rw [uh', zero_smul, zero_add]
      rw [e, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm, vh',
        one_smul]
    simp only [T, this, D]; exact fsum.symm
  have hpos : 0 < h := by rw [hh]; positivity
  have := all (h - 1) (by omega)
  rwa [Nat.sub_add_cancel hpos, T0, Th] at this

end EverettianProbability.OrdinalBorn
