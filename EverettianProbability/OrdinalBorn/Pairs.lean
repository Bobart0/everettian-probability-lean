import EverettianProbability.OrdinalBorn.Presentation
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
**FR.** Paires de projections à angle constant : forme normale, et principe de
transfert ramenant une comparaison universelle à une paire modèle de mêmes rangs
et de même angle, complétée par un bloc inactif arbitraire.

**EN.** Pairs of projections at a constant angle: normal form, and a transfer
principle reducing a universal comparison to a model pair with the same ranks and
angle, completed by an arbitrary inert block.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Matrix
open scoped ComplexConjugate

namespace EverettianProbability.OrdinalBorn

variable {K L : Type} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

/-- **FR.** Factorisation d'une projection. **EN.** Factorization of a projection. -/
theorem exists_factor {P : Matrix K K ℂ} (hP : IsPr P) :
    ∃ (r : ℕ) (v : Matrix K (Fin r) ℂ), vᴴ * v = 1 ∧ v * vᴴ = P := by
  have hH : P.IsHermitian := hP.1
  let U : Matrix K K ℂ := (hH.eigenvectorUnitary : Matrix K K ℂ)
  have hU1 : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2)
    simpa [star_eq_conjTranspose] using this
  have hU2 : U * Uᴴ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff.1 hH.eigenvectorUnitary.2)
    simpa [star_eq_conjTranspose] using this
  let lam : K → ℂ := fun i => (hH.eigenvalues i : ℂ)
  have hs : P = U * diagonal lam * Uᴴ := by
    have := hH.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using this
  have hd : diagonal lam = Uᴴ * P * U := by
    rw [hs]
    calc diagonal lam = (Uᴴ * U) * diagonal lam * (Uᴴ * U) := by
          rw [hU1, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hdd : diagonal lam * diagonal lam = diagonal lam := by
    rw [hd]
    calc Uᴴ * P * U * (Uᴴ * P * U) = Uᴴ * (P * (U * Uᴴ) * P) * U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU2, Matrix.mul_one, hP.2]
  have hl : ∀ i, lam i = 0 ∨ lam i = 1 := fun i => by
    have := congrFun (congrFun hdd i) i
    simp only [diagonal_mul_diagonal, diagonal_apply_eq] at this
    have h2 : lam i * (lam i - 1) = 0 := by linear_combination this
    rcases mul_eq_zero.1 h2 with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  classical
  let S := {i // lam i = 1}
  let e := Fintype.equivFin S
  refine ⟨Fintype.card S, fun k i => U k (e.symm i), ?_, ?_⟩
  · ext i j
    have := congrFun (congrFun hU1 (e.symm i)) (e.symm j)
    simp only [Matrix.mul_apply, conjTranspose_apply, one_apply] at this ⊢
    rw [this]
    simp only [Subtype.coe_inj, EmbeddingLike.apply_eq_iff_eq]
  · conv_rhs => rw [hs]
    ext k l
    conv_rhs => rw [Matrix.mul_apply]
    simp only [mul_diagonal]
    simp only [Matrix.mul_apply, conjTranspose_apply]
    rw [e.symm.sum_comp (fun s : S => U k s * star (U l s)),
      ← Finset.sum_subtype (Finset.univ.filter fun i => lam i = 1) (p := fun i => lam i = 1)
        (by simp) (fun i => U k i * star (U l i)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hl i with h | h
    · rw [h]; simp
    · rw [h]; simp

theorem trace_factor {r : ℕ} {v : Matrix K (Fin r) ℂ} (h : vᴴ * v = 1) :
    (v * vᴴ).trace = r := by
  rw [trace_mul_comm, h, trace_one, Fintype.card_fin]

theorem exists_factor' {P : Matrix K K ℂ} (hP : IsPr P) {r : ℕ} (ht : P.trace = r) :
    ∃ v : Matrix K (Fin r) ℂ, vᴴ * v = 1 ∧ v * vᴴ = P := by
  obtain ⟨r', v, h1, h2⟩ := exists_factor hP
  have : (r' : ℂ) = r := by rw [← ht, ← h2, trace_factor h1]
  obtain rfl : r' = r := by exact_mod_cast this
  exact ⟨v, h1, h2⟩

theorem eq_zero_of_trace {P : Matrix K K ℂ} (hP : IsPr P) (ht : P.trace = 0) : P = 0 := by
  obtain ⟨v, _, h2⟩ := exists_factor' hP (r := 0) (by simpa using ht)
  rw [← h2]; ext i j; simp [Matrix.mul_apply]

theorem IsPr.one_sub {P : Matrix K K ℂ} (hP : IsPr P) : IsPr (1 - P) := by
  refine ⟨by rw [conjTranspose_sub, conjTranspose_one, hP.1], ?_⟩
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP.2, sub_self,
    sub_zero]

theorem isPr_vv {r : ℕ} {v : Matrix K (Fin r) ℂ} (h : vᴴ * v = 1) : IsPr (v * vᴴ) := by
  refine ⟨by rw [conjTranspose_mul, conjTranspose_conjTranspose], ?_⟩
  calc v * vᴴ * (v * vᴴ) = v * (vᴴ * v) * vᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one]

theorem IsPr.add {P Q : Matrix K K ℂ} (hP : IsPr P) (hQ : IsPr Q) (h : P * Q = 0) :
    IsPr (P + Q) := by
  have h' : Q * P = 0 := by
    have := congrArg conjTranspose h
    rwa [conjTranspose_mul, hP.1, hQ.1, conjTranspose_zero] at this
  refine ⟨by rw [conjTranspose_add, hP.1, hQ.1], ?_⟩
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hP.2, hQ.2, h, h', add_zero, zero_add]

theorem IsPr.sub {P Q : Matrix K K ℂ} (hP : IsPr P) (hQ : IsPr Q) (h : Q * P = P) :
    IsPr (Q - P) := by
  have h' : P * Q = P := by
    have := congrArg conjTranspose h
    rwa [conjTranspose_mul, hP.1, hQ.1] at this
  refine ⟨by rw [conjTranspose_sub, hP.1, hQ.1], ?_⟩
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP.2, hQ.2, h, h', sub_self, sub_zero]

/-- **FR.** Forme normale d'une paire à angle constant. **EN.** Normal form. -/
theorem normal_form {P R : Matrix K K ℂ} (hP : IsPr P) (hR : IsPr R) {c : ℝ} (c0 : 0 < c)
    (c1 : c < 1) (hc : P * R * P = (c : ℂ) • P) {r g : ℕ} (tP : P.trace = r)
    (tR : R.trace = (r + g : ℕ)) :
    ∃ (a b : Matrix K (Fin r) ℂ) (d : Matrix K (Fin g) ℂ), aᴴ * a = 1 ∧ bᴴ * b = 1 ∧ dᴴ * d = 1 ∧
      aᴴ * b = 0 ∧ aᴴ * d = 0 ∧ bᴴ * d = 0 ∧ P = a * aᴴ ∧
      R = ((√c : ℂ) • a + (√(1 - c) : ℂ) • b) * ((√c : ℂ) • a + (√(1 - c) : ℂ) • b)ᴴ + d * dᴴ ∧
      R * d = d := by
  obtain ⟨a, ha, haP⟩ := exists_factor' hP tP
  have s0 : (√c : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 c0).ne'
  have s1 : (√(1 - c) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (sub_pos.2 c1)).ne'
  have q0 : (√c : ℂ) * √c = c := by exact_mod_cast Real.mul_self_sqrt c0.le
  have q1 : (√(1 - c) : ℂ) * √(1 - c) = 1 - c := by
    exact_mod_cast Real.mul_self_sqrt (sub_pos.2 c1).le
  have aRa : aᴴ * R * a = (c : ℂ) • 1 := by
    have : aᴴ * (P * R * P) * a = (c : ℂ) • (aᴴ * P * a) := by
      rw [hc, Matrix.mul_smul, Matrix.smul_mul]
    rw [← haP] at this
    calc aᴴ * R * a = (aᴴ * a) * aᴴ * R * a * (aᴴ * a) := by rw [ha, Matrix.one_mul, Matrix.mul_one]
      _ = aᴴ * (a * aᴴ * R * (a * aᴴ)) * a := by simp only [Matrix.mul_assoc]
      _ = (c : ℂ) • ((aᴴ * a) * (aᴴ * a)) := by rw [this]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [ha, Matrix.one_mul]
  let ℓ : Matrix K (Fin r) ℂ := (√c : ℂ)⁻¹ • (R * a)
  let b : Matrix K (Fin r) ℂ := (√(1 - c) : ℂ)⁻¹ • (ℓ - (√c : ℂ) • a)
  have hℓ : ℓ = (√c : ℂ) • a + (√(1 - c) : ℂ) • b := by
    simp only [b, smul_smul, mul_inv_cancel₀ s1, one_smul]; abel
  have aℓ : aᴴ * ℓ = (√c : ℂ) • 1 := by
    simp only [ℓ, Matrix.mul_smul, ← Matrix.mul_assoc, aRa, smul_smul]
    rw [← q0, inv_mul_cancel_left₀ s0]
  have ℓa : ℓᴴ * a = (√c : ℂ) • 1 := by
    have := congrArg conjTranspose aℓ
    simpa [conjTranspose_mul, conjTranspose_smul] using this
  have cs : ∀ x : ℝ, star (x : ℂ) = x := fun x => Complex.conj_ofReal x
  have ℓℓ : ℓᴴ * ℓ = 1 := by
    simp only [ℓ, conjTranspose_smul, conjTranspose_mul, hR.1, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, star_inv₀, cs]
    rw [show aᴴ * R * (R * a) = aᴴ * (R * R) * a by simp only [Matrix.mul_assoc], hR.2, aRa,
      smul_smul, ← q0]
    rw [show (√c : ℂ)⁻¹ * (√c : ℂ)⁻¹ * (√c * √c) = 1 by field_simp, one_smul]
  have ab : aᴴ * b = 0 := by
    simp only [b, Matrix.mul_smul, Matrix.mul_sub, aℓ, ha, sub_self, smul_zero]
  have bb : bᴴ * b = 1 := by
    have : (ℓ - (√c : ℂ) • a)ᴴ * (ℓ - (√c : ℂ) • a) = (1 - (c : ℂ)) • 1 := by
      simp only [conjTranspose_sub, conjTranspose_smul, cs, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, ℓℓ, ℓa, aℓ, ha, smul_smul, q0]
      module
    simp only [b, conjTranspose_smul, star_inv₀, cs, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      this]
    rw [← q1, show (√(1 - c) : ℂ)⁻¹ * ((√(1 - c) : ℂ)⁻¹ * (√(1 - c) * √(1 - c))) = 1 by field_simp,
      one_smul]
  have Rℓ : R * ℓ = ℓ := by
    simp only [ℓ, Matrix.mul_smul, ← Matrix.mul_assoc, hR.2]
  have hℓP := isPr_vv ℓℓ
  have hG : IsPr (R - ℓ * ℓᴴ) := hℓP.sub hR (by rw [← Matrix.mul_assoc, Rℓ])
  obtain ⟨d, hd, hdG⟩ := exists_factor' hG (r := g) (by
    rw [trace_sub, tR, trace_factor ℓℓ]; push_cast; ring)
  have Gd : (R - ℓ * ℓᴴ) * d = d := by rw [← hdG, Matrix.mul_assoc, hd, Matrix.mul_one]
  have ℓd : ℓᴴ * d = 0 := by
    have : ℓᴴ * (R - ℓ * ℓᴴ) = 0 := by
      have r1 : ℓᴴ * R = ℓᴴ := by
        have := congrArg conjTranspose Rℓ; rwa [conjTranspose_mul, hR.1] at this
      rw [Matrix.mul_sub, r1, ← Matrix.mul_assoc, ℓℓ, Matrix.one_mul, sub_self]
    rw [← Gd, ← Matrix.mul_assoc, this, Matrix.zero_mul]
  have Rd : R * d = d := by
    have := Gd
    rwa [Matrix.sub_mul, Matrix.mul_assoc, ℓd, Matrix.mul_zero, sub_zero] at this
  have ad : aᴴ * d = 0 := by
    have e1 : aᴴ * R = (√c : ℂ) • ℓᴴ := by
      simp only [ℓ, conjTranspose_smul, conjTranspose_mul, hR.1, star_inv₀, cs, smul_smul,
        mul_inv_cancel₀ s0, one_smul]
    rw [← Rd, ← Matrix.mul_assoc, e1, Matrix.smul_mul, ℓd, smul_zero]
  have bd : bᴴ * d = 0 := by
    simp only [b, conjTranspose_smul, conjTranspose_sub, Matrix.smul_mul, Matrix.sub_mul, ℓd, ad,
      smul_zero, sub_self]
  refine ⟨a, b, d, ha, bb, hd, ab, ad, bd, haP.symm, ?_, Rd⟩
  rw [← hℓ, hdG]; abel

private theorem zero_swap {m n : ℕ} {x : Matrix K (Fin m) ℂ} {y : Matrix K (Fin n) ℂ}
    (h : xᴴ * y = 0) : yᴴ * x = 0 := by
  have := congrArg conjTranspose h
  rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at this

/-- **FR.** Isométrie envoyant une paire modèle dans une paire donnée.
**EN.** Isometry carrying a model pair into a given pair. -/
theorem exists_isometry {P R : Matrix K K ℂ} (hP : IsPr P) (hR : IsPr R)
    {P₀ R₀ : Matrix L L ℂ} (hP₀ : IsPr P₀) (hR₀ : IsPr R₀) {c : ℝ} (c0 : 0 < c) (c1 : c < 1)
    (hc : P * R * P = (c : ℂ) • P) (hc₀ : P₀ * R₀ * P₀ = (c : ℂ) • P₀) {r g₀ g₁ : ℕ}
    (tP : P.trace = r) (tR : R.trace = (r + (g₀ + g₁) : ℕ)) (tP₀ : P₀.trace = r)
    (tR₀ : R₀.trace = (r + g₀ : ℕ)) (hcard : Fintype.card L = 2 * r + g₀)
    {C : Matrix K K ℂ} (CP : C * P = 0) (CR : C * R = 0) :
    ∃ V : Matrix K L ℂ, Vᴴ * V = 1 ∧ P * V = V * P₀ ∧ R * V = V * R₀ ∧ P * (V * Vᴴ) = P ∧
      C * V = 0 := by
  obtain ⟨a, b, d, aa, bb, dd, ab, ad, bd, eP, eR, Rd⟩ := normal_form hP hR c0 c1 hc tP tR
  obtain ⟨a', b', d', aa', bb', dd', ab', ad', bd', eP', eR', Rd'⟩ :=
    normal_form hP₀ hR₀ c0 c1 hc₀ tP₀ tR₀
  have ba := zero_swap ab; have da := zero_swap ad; have db := zero_swap bd
  have ba' := zero_swap ab'; have da' := zero_swap ad'; have db' := zero_swap bd'
  -- complétude du modèle
  have full : a' * a'ᴴ + b' * b'ᴴ + d' * d'ᴴ = 1 := by
    have p1 := (isPr_vv aa').add (isPr_vv bb') (by
      rw [show a' * a'ᴴ * (b' * b'ᴴ) = a' * (a'ᴴ * b') * b'ᴴ by simp only [Matrix.mul_assoc], ab',
        Matrix.mul_zero, Matrix.zero_mul])
    have p2 := p1.add (isPr_vv dd') (by
      rw [Matrix.add_mul,
        show a' * a'ᴴ * (d' * d'ᴴ) = a' * (a'ᴴ * d') * d'ᴴ by simp only [Matrix.mul_assoc],
        show b' * b'ᴴ * (d' * d'ᴴ) = b' * (b'ᴴ * d') * d'ᴴ by simp only [Matrix.mul_assoc], ad', bd']
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero])
    have := eq_zero_of_trace p2.one_sub (by
      rw [trace_sub, trace_add, trace_add, trace_factor aa', trace_factor bb', trace_factor dd',
        trace_one, hcard]
      push_cast; ring)
    exact (sub_eq_zero.1 this).symm
  let ι₀ : Fin g₀ → Fin (g₀ + g₁) := Fin.castAdd g₁
  let d0 : Matrix K (Fin g₀) ℂ := d.submatrix id ι₀
  have sub1 : ∀ {m : ℕ} (x : Matrix K (Fin m) ℂ), xᴴ * d = 0 → xᴴ * d0 = 0 := fun x hx => by
    ext i j
    have := congrFun (congrFun hx i) (ι₀ j)
    simpa [d0, Matrix.mul_apply] using this
  have dd0 : d0ᴴ * d0 = 1 := by
    ext i j
    have := congrFun (congrFun dd (ι₀ i)) (ι₀ j)
    simp only [d0, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id, one_apply] at this ⊢
    rw [this]; simp [ι₀, Fin.ext_iff]
  have ad0 := sub1 a ad
  have bd0 := sub1 b bd
  have d0a := zero_swap ad0
  have d0b := zero_swap bd0
  have Rd0 : R * d0 = d0 := by
    ext i j
    have := congrFun (congrFun Rd i) (ι₀ j)
    simpa [d0, Matrix.mul_apply] using this
  have cs : ∀ x : ℝ, star (x : ℂ) = x := fun x => Complex.conj_ofReal x
  let ℓ := (√c : ℂ) • a + (√(1 - c) : ℂ) • b
  let ℓ' := (√c : ℂ) • a' + (√(1 - c) : ℂ) • b'
  have dℓ : dᴴ * ℓ = 0 := by
    simp only [ℓ, Matrix.mul_add, Matrix.mul_smul, da, db, smul_zero, add_zero]
  have d'ℓ : ℓ'ᴴ * d' = 0 := by
    simp only [ℓ', conjTranspose_add, conjTranspose_smul, Matrix.add_mul, Matrix.smul_mul, ad', bd',
      smul_zero, add_zero]
  have ℓa : ℓᴴ * a = (√c : ℂ) • 1 := by
    simp only [ℓ, conjTranspose_add, conjTranspose_smul, cs, Matrix.add_mul, Matrix.smul_mul, aa, ba,
      smul_zero, add_zero]
  have ℓb : ℓᴴ * b = (√(1 - c) : ℂ) • 1 := by
    simp only [ℓ, conjTranspose_add, conjTranspose_smul, cs, Matrix.add_mul, Matrix.smul_mul, ab, bb,
      smul_zero, zero_add]
  obtain ⟨V, hVd⟩ : ∃ V : Matrix K L ℂ, V = a * a'ᴴ + b * b'ᴴ + d0 * d'ᴴ := ⟨_, rfl⟩
  have xV : ∀ {m : ℕ} (x : Matrix K (Fin m) ℂ),
      xᴴ * V = (xᴴ * a) * a'ᴴ + (xᴴ * b) * b'ᴴ + (xᴴ * d0) * d'ᴴ := fun x => by
    simp only [hVd, Matrix.mul_add, Matrix.mul_assoc]
  have Vx : ∀ {m : ℕ} (x : Matrix L (Fin m) ℂ),
      V * x = a * (a'ᴴ * x) + b * (b'ᴴ * x) + d0 * (d'ᴴ * x) := fun x => by
    simp only [hVd, Matrix.add_mul, Matrix.mul_assoc]
  have aV : aᴴ * V = a'ᴴ := by rw [xV, aa, ab, ad0]; simp
  have bV : bᴴ * V = b'ᴴ := by rw [xV, ba, bb, bd0]; simp
  have d0V : d0ᴴ * V = d'ᴴ := by rw [xV, d0a, d0b, dd0]; simp
  have dV : d * (dᴴ * V) = d0 * d'ᴴ := by
    rw [xV, da, db]
    simp only [Matrix.zero_mul, zero_add]
    rw [← Matrix.mul_assoc]; congr 1
    ext i j
    have h1 : d * (dᴴ * d) = d := by rw [dd, Matrix.mul_one]
    have := congrFun (congrFun h1 i) (ι₀ j)
    simpa [d0, Matrix.mul_apply] using this
  have Va : V * a' = a := by rw [Vx, aa', ba', da']; simp
  have Vb : V * b' = b := by rw [Vx, ab', bb', db']; simp
  have Vd : V * d' = d0 := by rw [Vx, ad', bd', dd']; simp
  have Vℓ : V * ℓ' = ℓ := by
    simp only [ℓ', ℓ, Matrix.mul_add, Matrix.mul_smul, Va, Vb]
  have ℓV : ℓᴴ * V = ℓ'ᴴ := by
    simp only [ℓ', ℓ, conjTranspose_add, conjTranspose_smul, Matrix.add_mul, Matrix.smul_mul, aV, bV]
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · have : Vᴴ = a' * aᴴ + b' * bᴴ + d' * d0ᴴ := by
      simp only [hVd, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [this]
    simp only [Matrix.add_mul, Matrix.mul_assoc, aV, bV, d0V]
    exact full
  · rw [eP, eP', Matrix.mul_assoc, aV, ← Matrix.mul_assoc, Va]
  · rw [eR, eR']
    change (ℓ * ℓᴴ + d * dᴴ) * V = V * (ℓ' * ℓ'ᴴ + d' * d'ᴴ)
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc, ℓV, dV,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Vℓ, Vd]
  · have : Vᴴ = a' * aᴴ + b' * bᴴ + d' * d0ᴴ := by
      simp only [hVd, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [eP, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ, aV, this]
    simp only [Matrix.mul_add, ← Matrix.mul_assoc a'ᴴ, aa', ab', ad', Matrix.one_mul, Matrix.zero_mul,
      add_zero]
  · have Ca : C * a = 0 := by
      have : a = P * a := by rw [eP, Matrix.mul_assoc, aa, Matrix.mul_one]
      rw [this, ← Matrix.mul_assoc, CP, Matrix.zero_mul]
    have Cd : C * d0 = 0 := by rw [← Rd0, ← Matrix.mul_assoc, CR, Matrix.zero_mul]
    have Cl : C * ℓ = 0 := by
      have : R * ℓ = ℓ := by
        rw [eR]
        change (ℓ * ℓᴴ + d * dᴴ) * ℓ = ℓ
        have q : ℓᴴ * ℓ = 1 := by
          have : ℓᴴ * ℓ = (√c : ℂ) • (ℓᴴ * a) + (√(1 - c) : ℂ) • (ℓᴴ * b) := by
            conv_lhs => rw [show ℓ = (√c : ℂ) • a + (√(1 - c) : ℂ) • b from rfl]
            rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
          rw [this, ℓa, ℓb, smul_smul, smul_smul, ← add_smul]
          have : (√c : ℂ) * √c + √(1 - c) * √(1 - c) = 1 := by
            have h1 := Real.mul_self_sqrt c0.le
            have h2 := Real.mul_self_sqrt (sub_pos.2 c1).le
            have : √c * √c + √(1 - c) * √(1 - c) = 1 := by rw [h1, h2]; ring
            exact_mod_cast this
          rw [this, one_smul]
        rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, q, dℓ, Matrix.mul_one,
          Matrix.mul_zero, add_zero]
      rw [← this, ← Matrix.mul_assoc, CR, Matrix.zero_mul]
    have Cb : C * b = 0 := by
      have s1 : (√(1 - c) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (sub_pos.2 c1)).ne'
      have := Cl
      simp only [ℓ, Matrix.mul_add, Matrix.mul_smul, Ca, smul_zero, zero_add] at this
      exact (smul_eq_zero.1 this).resolve_left s1
    simp only [hVd, Matrix.mul_add, ← Matrix.mul_assoc, Ca, Cb, Cd, Matrix.zero_mul, add_zero]

section Transfer
variable {ι H : Type*} [DecidableEq ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N : RegisterNet ι H} {le : Rel N}

/-- **FR.** Principe de transfert. **EN.** Transfer principle. -/
theorem UL_transfer {P R C : Matrix K K ℂ} (hP : IsPr P) (hR : IsPr R) (hC : IsPr C)
    (CP : C * P = 0) (CR : C * R = 0)
    {P₀ R₀ : Matrix L L ℂ} (hP₀ : IsPr P₀) (hR₀ : IsPr R₀) {c : ℝ} (c0 : 0 < c) (c1 : c < 1)
    (hc : P * R * P = (c : ℂ) • P) (hc₀ : P₀ * R₀ * P₀ = (c : ℂ) • P₀) {r g₀ g₁ : ℕ}
    (tP : P.trace = r) (tR : R.trace = (r + (g₀ + g₁) : ℕ)) (tP₀ : P₀.trace = r)
    (tR₀ : R₀.trace = (r + g₀ : ℕ)) (hcard : Fintype.card L = 2 * r + g₀)
    (hyp : ∀ (n : ℕ) (C₁ C₂ : Matrix (Fin n) (Fin n) ℂ), IsPr C₁ → IsPr C₂ → C₂ * C₁ = C₁ →
      (C₂ - C₁).trace = g₁ → UL le (fromBlocks P₀ 0 0 C₁) (fromBlocks R₀ 0 0 C₂)) :
    UL le (P + C) (R + C) := by
  obtain ⟨V, VV, PV, RV, PVV, CV⟩ := exists_isometry hP hR hP₀ hR₀ c0 c1 hc hc₀ tP tR tP₀ tR₀
    hcard CP CR
  have hQ : IsPr (V * Vᴴ) := by
    refine ⟨by rw [conjTranspose_mul, conjTranspose_conjTranspose], ?_⟩
    calc V * Vᴴ * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [VV, Matrix.mul_one]
  obtain ⟨n, T, TT, eT⟩ := exists_factor hQ.one_sub
  have VT : Vᴴ * T = 0 := by
    have h1 : Vᴴ * T * Tᴴ = 0 := by
      rw [Matrix.mul_assoc, eT, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, VV,
        Matrix.one_mul, sub_self]
    calc Vᴴ * T = Vᴴ * T * (Tᴴ * T) := by rw [TT, Matrix.mul_one]
      _ = Vᴴ * T * Tᴴ * T := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.zero_mul]
  have TV : Tᴴ * V = 0 := by
    have := congrArg conjTranspose VT
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at this
  have VC : Vᴴ * C = 0 := by
    have := congrArg conjTranspose CV
    rwa [conjTranspose_mul, hC.1, conjTranspose_zero] at this
  let W : Matrix K (L ⊕ Fin n) ℂ := fromCols V T
  have W1 : Wᴴ * W = 1 := by
    simp only [W, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, VV, VT,
      TV, TT, fromBlocks_one]
  have W2 : W * Wᴴ = 1 := by
    simp only [W, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, eT]
    abel
  have cj3 : ∀ (M : Matrix K K ℂ) (M₀ : Matrix L L ℂ), Vᴴ * M * V = M₀ → Vᴴ * M * T = 0 →
      Tᴴ * M * V = 0 → Wᴴ * M * W = fromBlocks M₀ 0 0 (Tᴴ * M * T) := by
    intro M M₀ h1 h2 h3
    simp only [W, conjTranspose_fromCols_eq_fromRows_conjTranspose]
    rw [fromRows_mul, fromRows_mul_fromCols, h1, h2, h3]
  have PT : P * T = 0 := by
    rw [← PVV, Matrix.mul_assoc, Matrix.mul_assoc, VT, Matrix.mul_zero, Matrix.mul_zero]
  have TP : Tᴴ * P = 0 := by
    have := congrArg conjTranspose PT
    rwa [conjTranspose_mul, hP.1, conjTranspose_zero] at this
  have VR : Vᴴ * R = R₀ * Vᴴ := by
    have := congrArg conjTranspose RV
    rwa [conjTranspose_mul, conjTranspose_mul, hR.1, hR₀.1] at this
  have hRC : IsPr (R + C) := by rw [add_comm]; exact hC.add hR CR
  have hPC : IsPr (P + C) := by rw [add_comm]; exact hC.add hP CP
  have RCc : R * C = 0 := by
    have := congrArg conjTranspose CR
    rwa [conjTranspose_mul, hC.1, hR.1, conjTranspose_zero] at this
  have e1 : Wᴴ * (P + C) * W = fromBlocks P₀ 0 0 (Tᴴ * (P + C) * T) := by
    refine cj3 _ _ ?_ ?_ ?_
    · rw [Matrix.mul_add, VC, add_zero, Matrix.mul_assoc, PV, ← Matrix.mul_assoc, VV, Matrix.one_mul]
    · rw [Matrix.mul_add, VC, add_zero, Matrix.mul_assoc, PT, Matrix.mul_zero]
    · rw [Matrix.mul_assoc, Matrix.add_mul, CV, add_zero, PV, ← Matrix.mul_assoc, TV, Matrix.zero_mul]
  have e2 : Wᴴ * (R + C) * W = fromBlocks R₀ 0 0 (Tᴴ * (R + C) * T) := by
    refine cj3 _ _ ?_ ?_ ?_
    · rw [Matrix.mul_add, VC, add_zero, Matrix.mul_assoc, RV, ← Matrix.mul_assoc, VV, Matrix.one_mul]
    · rw [Matrix.mul_add, VC, add_zero, VR, Matrix.mul_assoc, VT, Matrix.mul_zero]
    · rw [Matrix.mul_assoc, Matrix.add_mul, CV, add_zero, RV, ← Matrix.mul_assoc, TV, Matrix.zero_mul]
  have q1 := hPC.conj W2
  have q2 := hRC.conj W2
  rw [e1] at q1; rw [e2] at q2
  have blk : ∀ {A : Matrix L L ℂ} {D : Matrix (Fin n) (Fin n) ℂ}, IsPr (fromBlocks A 0 0 D) →
      IsPr D := fun {A D} h => by
    refine ⟨?_, ?_⟩
    · have := h.1; rw [fromBlocks_conjTranspose] at this; exact (fromBlocks_inj.1 this).2.2.2
    · have := h.2; rw [fromBlocks_multiply] at this
      have := (fromBlocks_inj.1 this).2.2.2
      rwa [Matrix.zero_mul, zero_add] at this
  have eC1 : Tᴴ * (P + C) * T = Tᴴ * C * T := by rw [Matrix.mul_add, TP, zero_add]
  have := hyp n (Tᴴ * (P + C) * T) (Tᴴ * (R + C) * T) (blk q1) (blk q2) (by
    rw [eC1]
    calc Tᴴ * (R + C) * T * (Tᴴ * C * T) = Tᴴ * (R + C) * (T * Tᴴ) * C * T := by
          simp only [Matrix.mul_assoc]
      _ = Tᴴ * (R + C) * C * T := by
          rw [eT, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
            show Tᴴ * (R + C) * (V * Vᴴ) * C = Tᴴ * (R + C) * V * (Vᴴ * C) by
              simp only [Matrix.mul_assoc], VC, Matrix.mul_zero, sub_zero]
      _ = _ := by rw [Matrix.mul_assoc Tᴴ, Matrix.add_mul, RCc, hC.2, zero_add]) (by
    have : Tᴴ * (R + C) * T - Tᴴ * (P + C) * T = Tᴴ * R * T := by
      rw [eC1, Matrix.mul_add, Matrix.add_mul]; abel
    rw [this, trace_mul_comm, ← Matrix.mul_assoc, eT, Matrix.sub_mul, Matrix.one_mul, trace_sub, tR,
      Matrix.mul_assoc, trace_mul_comm, VR, Matrix.mul_assoc, VV, Matrix.mul_one, tR₀]
    push_cast; ring)
  rw [← e1, ← e2] at this
  exact UL.of_conj W W1 W2 this

/-- **FR.** Comparaison à angle constant : `r` plans, `24` axes de plus.
**EN.** Constant-angle comparison: `r` planes and `24` extra axes. -/
def Claim (le : Rel N) (c : ℝ) (r : ℕ) : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (P R C : Matrix K K ℂ), IsPr P → IsPr R → IsPr C →
    C * P = 0 → C * R = 0 → P * R * P = (c : ℂ) • P → P.trace = r → R.trace = (r + 24 : ℕ) →
    UL le (P + C) (R + C)
end Transfer

end EverettianProbability.OrdinalBorn
