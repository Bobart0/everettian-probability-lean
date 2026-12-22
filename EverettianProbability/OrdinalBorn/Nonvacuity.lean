import EverettianProbability.OrdinalBorn.Theorem
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
**FR.** Modèle concret : une infinité de registres, d'alphabet `ℕ`, tous vierges
sauf un nombre fini. L'espace est `ℓ²` des configurations à support fini. Il
habite `RegisterNet`, et l'ordre des poids y satisfait les quatre principes.

**EN.** Concrete model: infinitely many registers with alphabet `ℕ`, all but
finitely many blank. The space is `ℓ²` of finitely supported configurations. It
inhabits `RegisterNet`, and the order of weights satisfies the four principles.
-/

set_option linter.unusedSectionVars false

noncomputable section

open scoped InnerProductSpace ENNReal

namespace EverettianProbability.OrdinalBorn.Model

variable {ι : Type} [DecidableEq ι]

abbrev Cfg (ι : Type) := ι →₀ ℕ
abbrev Hs (ι : Type) := lp (fun _ : Cfg ι => ℂ) 2

/-- Part of a configuration inside / outside a region. -/
noncomputable def ins (R : Finset ι) (c : Cfg ι) : Cfg ι := c.filter (· ∈ R)
noncomputable def out (R : Finset ι) (c : Cfg ι) : Cfg ι := c.filter (· ∉ R)

theorem ins_add_out (R : Finset ι) (c : Cfg ι) : ins R c + out R c = c :=
  Finsupp.filter_pos_add_filter_neg c _
theorem ins_apply (R : Finset ι) (c : Cfg ι) (i : ι) : ins R c i = if i ∈ R then c i else 0 := by
  simp only [ins, Finsupp.filter_apply]
theorem out_apply (R : Finset ι) (c : Cfg ι) (i : ι) : out R c i = if i ∈ R then 0 else c i := by
  simp only [out, Finsupp.filter_apply]; split_ifs <;> simp_all

theorem pair_inj (R : Finset ι) : Function.Injective fun c : Cfg ι => (ins R c, out R c) :=
  fun c d h => by
    have h1 : ins R c = ins R d := (Prod.ext_iff.1 h).1
    have h2 : out R c = out R d := (Prod.ext_iff.1 h).2
    rw [← ins_add_out R c, ← ins_add_out R d, h1, h2]

theorem sq_summable (f : Hs ι) : Summable fun c => ‖f c‖ ^ 2 := by
  have := (lp.memℓp f).summable (by norm_num)
  simpa using this

theorem norm_sq (f : Hs ι) : ‖f‖ ^ 2 = ∑' c, ‖f c‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  simpa using this

theorem pair_summable (x f : Hs ι) :
    Summable fun p : Cfg ι × Cfg ι => ‖x p.1‖ ^ 2 * ‖f p.2‖ ^ 2 :=
  Summable.mul_of_nonneg (f := fun c => ‖x c‖ ^ 2) (g := fun c => ‖f c‖ ^ 2) (sq_summable x)
    (sq_summable f) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)

theorem prod_summable (R : Finset ι) (x f : Hs ι) :
    Summable fun c : Cfg ι => ‖x (ins R c)‖ ^ 2 * ‖f (out R c)‖ ^ 2 :=
  (pair_summable x f).comp_injective (i := fun c : Cfg ι => (ins R c, out R c)) (pair_inj R)

theorem prod_le (R : Finset ι) (x f : Hs ι) :
    ∑' c : Cfg ι, ‖x (ins R c)‖ ^ 2 * ‖f (out R c)‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖f‖ ^ 2 := by
  rw [norm_sq x, norm_sq f, (sq_summable x).tsum_mul_tsum (sq_summable f) (pair_summable x f)]
  exact tsum_comp_le_tsum_of_inj (i := fun c : Cfg ι => (ins R c, out R c)) (pair_summable x f)
    (fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pair_inj R)

theorem mem_T (R : Finset ι) (x f : Hs ι) :
    Memℓp (fun c : Cfg ι => x (ins R c) * f (out R c)) 2 := by
  refine memℓp_gen ?_
  have := prod_summable R x f
  refine this.congr fun c => ?_
  simp [mul_pow]

/-- `(T x f)(c) = x(c inside R) f(c outside R)`. -/
noncomputable def T (R : Finset ι) (x : Hs ι) : Hs ι →L[ℂ] Hs ι :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun c => x (ins R c) * f (out R c), mem_T R x f⟩
      map_add' := fun f g => by ext c; simp [mul_add]
      map_smul' := fun a f => by ext c; simp; ring } ‖x‖ (fun f => by
    refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [norm_sq, mul_pow]
    refine le_trans (le_of_eq (tsum_congr fun c => ?_)) (prod_le R x f)
    change ‖x (ins R c) * f (out R c)‖ ^ 2 = _
    rw [norm_mul, mul_pow])

theorem T_apply (R : Finset ι) (x f : Hs ι) (c : Cfg ι) :
    T R x f c = x (ins R c) * f (out R c) := rfl

noncomputable def δ (d : Cfg ι) : Hs ι := lp.single 2 d (1 : ℂ)

theorem δ_apply (d c : Cfg ι) : δ d c = if c = d then 1 else 0 := by
  simp only [δ, lp.single_apply]
  split_ifs with h
  · subst h; simp
  · simp [h]

theorem inner_δ (d : Cfg ι) (f : Hs ι) : ⟪δ d, f⟫_ℂ = f d := by
  simpa [δ] using lp.inner_single_left (𝕜 := ℂ) d (1 : ℂ) f

theorem ext_δ {f g : Hs ι} (h : ∀ d, ⟪δ d, f⟫_ℂ = ⟪δ d, g⟫_ℂ) : f = g := by
  ext d; rw [← inner_δ, ← inner_δ, h]

theorem ext_op {A B : Hs ι →L[ℂ] Hs ι} (h : ∀ d, A (δ d) = B (δ d)) : A = B := by
  have : star A = star B := by
    ext1 f
    refine ext_δ fun d => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, h]
  exact star_injective this

/-- Adjoint on basis vectors. -/
theorem Tstar_δ (R : Finset ι) (y : Hs ι) (d : Cfg ι) :
    star (T R y) (δ d) = star (y (ins R d)) • δ (out R d) := by
  refine ext_δ fun m => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, inner_δ, T_apply, inner_smul_right, inner_δ, δ_apply, δ_apply, map_mul]
  congr 1
  by_cases h : out R d = m
  · rw [if_pos h, if_pos h.symm, map_one]
  · rw [if_neg h, if_neg (Ne.symm h), map_zero]

/-- Vectors blank outside `R`. -/
def Sec (R : Finset ι) (x : Hs ι) : Prop := ∀ c, out R c ≠ 0 → x c = 0

theorem out_ins (R : Finset ι) (c : Cfg ι) : out R (ins R c) = 0 := by
  ext i; simp only [out_apply, ins_apply]; split_ifs <;> simp
theorem ins_out (R : Finset ι) (c : Cfg ι) : ins R (out R c) = 0 := by
  ext i; simp only [out_apply, ins_apply]; split_ifs <;> simp
theorem ins_ins (R : Finset ι) (c : Cfg ι) : ins R (ins R c) = ins R c := by
  ext i; simp only [ins_apply]; split_ifs <;> simp
theorem out_out (R : Finset ι) (c : Cfg ι) : out R (out R c) = out R c := by
  ext i; simp only [out_apply]; split_ifs <;> simp
theorem out_add (R : Finset ι) (c d : Cfg ι) : out R (c + d) = out R c + out R d := by
  ext i; simp only [out_apply, Finsupp.add_apply]; split_ifs <;> simp
theorem ins_add (R : Finset ι) (c d : Cfg ι) : ins R (c + d) = ins R c + ins R d := by
  ext i; simp only [ins_apply, Finsupp.add_apply]; split_ifs <;> simp
theorem ins_eq_of_out {R : Finset ι} {c : Cfg ι} (h : out R c = 0) : ins R c = c := by
  have := ins_add_out R c; rwa [h, add_zero] at this

/-- `T_y* T_z = ⟨y, z⟩ Q`, with `Q` the projection on configurations blank on `R`. -/
theorem TsT (R : Finset ι) {y z : Hs ι} (hy : Sec R y) (d : Cfg ι) :
    star (T R y) (T R z (δ d)) = (if ins R d = 0 then ⟪y, z⟫_ℂ else 0) • δ d := by
  refine ext_δ fun m => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_smul_right, inner_δ, δ_apply, lp.inner_eq_tsum]
  have key : ∀ c : Cfg ι, ⟪T R y (δ m) c, T R z (δ d) c⟫_ℂ =
      if out R c = m ∧ out R c = d then ⟪y (ins R c), z (ins R c)⟫_ℂ else 0 := fun c => by
    rw [T_apply, T_apply, δ_apply, δ_apply]
    by_cases h1 : out R c = m <;> by_cases h2 : out R c = d
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, mul_one, mul_one]
    · have h3 : ¬(out R c = m ∧ out R c = d) := fun h => h2 h.2
      rw [if_neg h2, if_neg h3, mul_zero]; exact inner_zero_right _
    · have h3 : ¬(out R c = m ∧ out R c = d) := fun h => h1 h.1
      rw [if_neg h1, if_neg h3, mul_zero]; exact inner_zero_left _
    · have h3 : ¬(out R c = m ∧ out R c = d) := fun h => h1 h.1
      rw [if_neg h1, if_neg h3, mul_zero]; exact inner_zero_left _
  simp only [key]
  by_cases hmd : m = d
  · subst hmd
    simp only [and_self, if_true, mul_one]
    by_cases hd : ins R m = 0
    · rw [if_pos hd, lp.inner_eq_tsum]
      have hm : out R m = m := by have := ins_add_out R m; rwa [hd, zero_add] at this
      -- réindexation c = r + m, r supporté dans R
      have inj : Function.Injective fun r : Cfg ι => r + m := add_left_injective m
      rw [← inj.tsum_eq]
      · refine tsum_congr fun r => ?_
        rw [out_add, hm, ins_add, hd, add_zero]
        by_cases hr : out R r = 0
        · rw [hr, zero_add, if_pos rfl, ins_eq_of_out hr]
        · rw [if_neg (by simpa using hr), hy r hr, inner_zero_left]
      · intro c hc
        rw [Function.mem_support] at hc
        have : out R c = m := by by_contra h; exact hc (if_neg h)
        exact ⟨ins R c, by change ins R c + m = c; rw [← this, ins_add_out]⟩
    · rw [if_neg hd]
      have : ∀ c : Cfg ι, out R c ≠ m := fun c h => hd (by rw [← h, ins_out])
      simp [this]
  · rw [if_neg hmd, mul_zero]
    have : ∀ c : Cfg ι, ¬(out R c = m ∧ out R c = d) := fun c h => hmd (h.1.symm.trans h.2)
    simp [this]

noncomputable def kb (R : Finset ι) (x y : Hs ι) : Hs ι →L[ℂ] Hs ι := T R x * star (T R y)

theorem kb_δ (R : Finset ι) (x y : Hs ι) (d : Cfg ι) :
    kb R x y (δ d) = star (y (ins R d)) • T R x (δ (out R d)) := by
  rw [kb, mul_apply_eq_comp, Tstar_δ, map_smul]

theorem kb_star (R : Finset ι) (x y : Hs ι) : star (kb R x y) = kb R y x := by
  rw [kb, kb, star_mul, star_star]

theorem kb_mul (R : Finset ι) {x y z w : Hs ι} (hy : Sec R y) :
    kb R x y * kb R z w = ⟪y, z⟫_ℂ • kb R x w := by
  refine ext_op fun d => ?_
  rw [mul_apply_eq_comp, kb_δ, map_smul, _root_.smul_apply, kb_δ]
  have : kb R x y (T R z (δ (out R d))) = ⟪y, z⟫_ℂ • T R x (δ (out R d)) := by
    rw [kb, mul_apply_eq_comp, TsT R hy, ins_out, if_pos rfl, map_smul]
  rw [this, smul_comm]

theorem T_zero (R : Finset ι) {x : Hs ι} (hx : Sec R x) : T R x (δ 0) = x := by
  ext c
  rw [T_apply, δ_apply]
  split_ifs with h
  · rw [ins_eq_of_out h, mul_one]
  · rw [hx c h, mul_zero]

theorem Tstar_sec (R : Finset ι) {y z : Hs ι} (hy : Sec R y) (hz : Sec R z) :
    star (T R y) z = ⟪y, z⟫_ℂ • δ 0 := by
  have := TsT R (z := z) hy 0
  rw [T_zero R hz, if_pos (by ext i; simp [ins_apply])] at this
  exact this

theorem kb_apply (R : Finset ι) {x y z : Hs ι} (hx : Sec R x) (hy : Sec R y) (hz : Sec R z) :
    kb R x y z = ⟪y, z⟫_ℂ • x := by
  rw [kb, mul_apply_eq_comp, Tstar_sec R hy hz, map_smul, T_zero R hx]

theorem out_comm (R R' : Finset ι) (c : Cfg ι) : out R (out R' c) = out R' (out R c) := by
  ext i; simp only [out_apply]; split_ifs <;> rfl
theorem ins_out_disj {R R' : Finset ι} (d : Disjoint R R') (c : Cfg ι) :
    ins R (out R' c) = ins R c := by
  ext i; simp only [out_apply, ins_apply]
  by_cases h : i ∈ R
  · simp [h, Finset.disjoint_left.1 d h]
  · simp [h]

theorem kb_T {R R' : Finset ι} (d : Disjoint R R') (x y x' : Hs ι) (e : Cfg ι) (he : ins R' e = 0) :
    kb R x y (T R' x' (δ e)) = star (y (ins R e)) • T R' x' (T R x (δ (out R e))) := by
  have key : star (T R y) (T R' x' (δ e)) = star (y (ins R e)) • T R' x' (δ (out R e)) := by
    refine ext_δ fun m => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_smul_right, inner_δ, T_apply, δ_apply, lp.inner_eq_tsum]
    have k1 : ∀ c : Cfg ι, ⟪T R y (δ m) c, T R' x' (δ e) c⟫_ℂ =
        if out R c = m ∧ out R' c = e then star (y (ins R e)) * x' (ins R' m) else 0 := fun c => by
      rw [T_apply, T_apply, δ_apply, δ_apply]
      by_cases h1 : out R c = m <;> by_cases h2 : out R' c = e
      · have a1 : ins R c = ins R e := by rw [← h2, ins_out_disj d]
        have a2 : ins R' c = ins R' m := by rw [← h1, ins_out_disj d.symm]
        simp [h1, h2, a1, a2, mul_comm]
      all_goals simp [h1, h2]
    simp only [k1]
    by_cases h : out R' m = out R e ∧ ins R m = 0
    · rw [if_pos h.1, mul_one, tsum_eq_single (m + ins R e)]
      · rw [if_pos]
        constructor
        · rw [out_add, out_ins, add_zero]
          have := ins_add_out R m; rwa [h.2, zero_add] at this
        · rw [out_add, h.1, ← ins_out_disj d (c := e)]
          have e' : out R' e = e := by have := ins_add_out R' e; rwa [he, zero_add] at this
          rw [e']
          have : out R' (ins R e) = ins R e := by
            ext i; simp only [out_apply, ins_apply]
            by_cases hi : i ∈ R
            · simp [hi, Finset.disjoint_left.1 d hi]
            · simp [hi]
          rw [this, add_comm, ins_add_out]
      · intro c hc
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hc (by rw [← h1, ← h2, ins_out_disj d, add_comm, ins_add_out])
    · have z1 : ∀ c : Cfg ι, ¬(out R c = m ∧ out R' c = e) := by
        rintro c ⟨h1, h2⟩
        exact h ⟨by rw [← h1, ← h2, out_comm], by rw [← h1, ins_out]⟩
      simp only [z1, if_false, tsum_zero]
      by_cases h1 : out R' m = out R e
      · exfalso
        have h2 : ins R m ≠ 0 := fun h2 => h ⟨h1, h2⟩
        apply h2
        rw [← ins_out_disj d m, h1, ins_out]
      · rw [if_neg h1]; simp
  rw [kb, mul_apply_eq_comp, key, map_smul]
  congr 1
  ext c
  simp only [T_apply]
  rw [ins_out_disj d, ins_out_disj d.symm, out_comm R R' c]; ring

theorem kb_comm {R R' : Finset ι} (d : Disjoint R R') (x y x' y' : Hs ι) :
    kb R x y * kb R' x' y' = kb R' x' y' * kb R x y := by
  refine ext_op fun e => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, kb_δ, kb_δ, map_smul, map_smul,
    kb_T d _ _ _ _ (ins_out R' e), kb_T d.symm _ _ _ _ (ins_out R e), ins_out_disj d,
    ins_out_disj d.symm, out_comm, smul_smul, smul_smul, mul_comm]
  congr 1
  ext c
  simp only [T_apply]
  rw [ins_out_disj d, ins_out_disj d.symm, out_comm R R' c]; ring

/-- Generators of a region. -/
def gens (S : Finset ι) : Set (Hs ι →L[ℂ] Hs ι) := {a | ∃ R ⊆ S, ∃ x y, a = kb R x y}

/-- Local algebra: bicommutant of the generators. -/
noncomputable def loc (S : Finset ι) : StarSubalgebra ℂ (Hs ι →L[ℂ] Hs ι) :=
  StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ (gens S) : Set (Hs ι →L[ℂ] Hs ι))

theorem gens_star (S : Finset ι) {a : Hs ι →L[ℂ] Hs ι} (ha : a ∈ gens S) : star a ∈ gens S := by
  obtain ⟨R, hR, x, y, rfl⟩ := ha; exact ⟨R, hR, y, x, kb_star R x y⟩

theorem mem_loc {S : Finset ι} {a : Hs ι →L[ℂ] Hs ι} :
    a ∈ loc S ↔ ∀ z, (∀ g ∈ gens S, g * z = z * g) → z * a = a * z := by
  have c1 : ∀ z, z ∈ StarSubalgebra.centralizer ℂ (gens S) ↔ ∀ g ∈ gens S, g * z = z * g := fun z => by
    rw [StarSubalgebra.mem_centralizer_iff]
    exact ⟨fun h g hg => (h g hg).1, fun h g hg => ⟨h g hg, h _ (gens_star S hg)⟩⟩
  rw [loc, StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h z hz; exact (h z ((c1 z).2 hz)).1
  · intro h z hz
    exact ⟨h z ((c1 z).1 hz), h _ ((c1 _).1 (star_mem hz))⟩

theorem gens_loc {S : Finset ι} {a : Hs ι →L[ℂ] Hs ι} (ha : a ∈ gens S) : a ∈ loc S :=
  mem_loc.2 fun _ hz => (hz a ha).symm

theorem loc_mono {S S' : Finset ι} (h : S ⊆ S') : loc S ≤ loc S' := fun _ ha =>
  mem_loc.2 fun z hz => mem_loc.1 ha z fun g ⟨R, hR, x, y, e⟩ => hz g ⟨R, hR.trans h, x, y, e⟩

theorem loc_comm {S S' : Finset ι} (d : Disjoint S S') {a b : Hs ι →L[ℂ] Hs ι} (ha : a ∈ loc S)
    (hb : b ∈ loc S') : a * b = b * a := by
  refine mem_loc.1 hb a fun g ⟨R', hR', x', y', e'⟩ => ?_
  refine mem_loc.1 ha g fun g' ⟨R, hR, x, y, e⟩ => ?_
  rw [e, e']
  exact kb_comm (Finset.disjoint_of_subset_left hR (Finset.disjoint_of_subset_right hR' d)) _ _ _ _

noncomputable def e (i : ι) (k l : ℕ) : Hs ι →L[ℂ] Hs ι :=
  kb {i} (δ (Finsupp.single i k)) (δ (Finsupp.single i l))

theorem sec_single (i : ι) (k : ℕ) : Sec {i} (δ (Finsupp.single i k)) := fun c hc => by
  rw [δ_apply, if_neg]
  rintro rfl
  apply hc
  ext j; simp only [out_apply, Finset.mem_singleton, Finsupp.zero_apply]
  by_cases h : j = i
  · simp [h]
  · simp [h]

theorem inner_δδ (c d : Cfg ι) : ⟪(δ c : Hs ι), δ d⟫_ℂ = if c = d then 1 else 0 := by
  rw [inner_δ, δ_apply]

/-- Vectors blank outside `R` form the sector `Sec R`. -/
theorem sec_of_blank {R : Finset ι} {x : Hs ι} (h : ∀ i ∉ R, e i 0 0 x = x) : Sec R x := by
  intro c hc
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hc
  rw [out_apply, Finsupp.zero_apply] at hi
  have hiR : i ∉ R := fun h => by simp [h] at hi
  rw [if_neg hiR] at hi
  have h1 := congrArg (fun f => ⟪(δ c : Hs ι), f⟫_ℂ) (h i hiR)
  change ⟪(δ c : Hs ι), e i 0 0 x⟫_ℂ = ⟪(δ c : Hs ι), x⟫_ℂ at h1
  rw [inner_δ, inner_δ] at h1
  rw [← h1, e, kb, mul_apply_eq_comp, T_apply, δ_apply, if_neg, zero_mul]
  intro h2
  have := DFunLike.congr_fun h2 i
  simp [ins_apply] at this
  exact hi this

/-- **FR.** Le modèle. **EN.** The model. -/
noncomputable def net (ι : Type) [DecidableEq ι] : RegisterNet ι (Hs ι) where
  loc := loc
  mono := loc_mono
  comm := loc_comm
  e := e
  e_mem i _ _ := gens_loc ⟨{i}, subset_rfl, _, _, rfl⟩
  e_mul i k l m n := by
    rw [e, e, kb_mul _ (sec_single i l), inner_δδ]
    simp only [Finsupp.single_injective i |>.eq_iff]
    split_ifs
    · rw [one_smul]; rfl
    · rw [zero_smul]
  e_star _ _ _ := kb_star _ _ _
  Ω := δ 0
  Ω_norm := by
    have h1 : ⟪(δ 0 : Hs ι), δ 0⟫_ℂ = 1 := by rw [inner_δδ, if_pos rfl]
    rw [inner_self_sq] at h1
    have h2 : ‖(δ 0 : Hs ι)‖ ^ 2 = 1 ^ 2 := by
      rw [one_pow]; exact Complex.ofReal_injective (h1.trans Complex.ofReal_one.symm)
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h2
  blank i := by
    have h0 : (0 : Cfg ι) = Finsupp.single i 0 := by simp
    have := kb_apply {i} (sec_single i 0) (sec_single i 0) (sec_single i 0)
    rw [inner_δδ, if_pos rfl, one_smul] at this
    rw [h0]; exact this
  kb := kb
  kb_mem R _ _ := gens_loc ⟨R, subset_rfl, _, _, rfl⟩
  kb_star := kb_star
  kb_mul R _ _ _ _ hy _ := kb_mul R (sec_of_blank hy)
  kb_apply R _ _ _ hx hy hz := kb_apply R (sec_of_blank hx) (sec_of_blank hy) (sec_of_blank hz)

/-- **FR.** Non-vacuité : les quatre principes ont un modèle.
**EN.** Nonvacuity: the four principles have a model. -/
theorem principles_nonvacuous : ∃ le : Rel (net ℕ), Principles (net ℕ) le :=
  ⟨_, weightOrder_principles (net ℕ)⟩

/-- **FR.** Témoin négatif. **EN.** Negative witness. -/
theorem principles_nontrivial : ∃ le : Rel (net ℕ), ¬ Principles (net ℕ) le :=
  ⟨_, totalRelation_not_principles (net ℕ)⟩

end EverettianProbability.OrdinalBorn.Model
