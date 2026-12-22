import EverettianProbability.OrdinalBorn.Principles

/-!
**FR.** Portes d'échange associées à une isométrie partielle de carré nul, et
lemme de changement de partage : un événement contrôlé garde son rang quand son
contrôle passe d'une région à la région partenaire. Aucune identification de
deux histoires n'intervient.

**EN.** Swap gates attached to a square-zero partial isometry, and the
control-switch lemma: a controlled event keeps its rank when its control moves
to the partner region. No two histories are ever identified.
-/

set_option linter.unusedSectionVars false

noncomputable section

open scoped InnerProductSpace

namespace EverettianProbability.OrdinalBorn

variable {ι H : Type*} [DecidableEq ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N : RegisterNet ι H}

/-- Splits disjointness goals between unions, inserts and singletons. -/
macro "dj" : tactic => `(tactic|
  (simp only [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_insert_left,
      Finset.disjoint_insert_right, Finset.disjoint_singleton_left, Finset.disjoint_singleton_right,
      Finset.mem_singleton, Finset.mem_union, Finset.mem_insert, not_or]
   repeat' apply And.intro
   all_goals first
     | assumption
     | exact Disjoint.symm (by assumption)
     | exact Ne.symm (by assumption)))

section Swap
variable {t : H →L[ℂ] H}

private theorem swap_sq (h1 : t * t = 0) (h2 : t * star t * t = t) :
    (t + star t + (1 - star t * t - t * star t)) *
      (t + star t + (1 - star t * t - t * star t)) = 1 := by
  have h1' : star t * star t = 0 := by rw [← star_mul, h1, star_zero]
  have h2' : star t * t * star t = star t := by
    have := congrArg star h2
    simpa only [star_mul, star_star, mul_assoc] using this
  obtain ⟨p, hp⟩ : ∃ p, p = star t * t := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = t * star t := ⟨_, rfl⟩
  have a1 : t * p = t := by rw [hp, ← mul_assoc, h2]
  have a2 : t * q = 0 := by rw [hq, ← mul_assoc, h1, zero_mul]
  have a3 : p * t = 0 := by rw [hp, mul_assoc, h1, mul_zero]
  have a4 : q * t = t := by rw [hq, h2]
  have b1 : star t * q = star t := by rw [hq, ← mul_assoc, h2']
  have b2 : star t * p = 0 := by rw [hp, ← mul_assoc, h1', zero_mul]
  have b3 : q * star t = 0 := by rw [hq, mul_assoc, h1', mul_zero]
  have b4 : p * star t = star t := by rw [hp, h2']
  have c1 : p * p = p := by nth_rw 1 [hp]; rw [mul_assoc, a1, hp]
  have c2 : q * q = q := by nth_rw 1 [hq]; rw [mul_assoc, b1, hq]
  have c3 : p * q = 0 := by nth_rw 1 [hp]; rw [mul_assoc, a2, mul_zero]
  have c4 : q * p = 0 := by nth_rw 1 [hq]; rw [mul_assoc, b2, mul_zero]
  rw [← hp, ← hq]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, h1, h1', ← hp, ← hq,
    a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4]
  abel

/-- **FR.** Porte d'échange. **EN.** Swap gate. -/
def swapGate (N : RegisterNet ι H) (S : Finset ι) (t : H →L[ℂ] H) (hm : t ∈ N.loc S)
    (h1 : t * t = 0) (h2 : t * star t * t = t) : Gate N where
  S := S
  U := t + star t + (1 - star t * t - t * star t)
  mem := by
    have hs := star_mem hm
    exact add_mem (add_mem hm hs) (sub_mem (sub_mem (one_mem _) (mul_mem hs hm)) (mul_mem hm hs))
  left := by
    have : star (t + star t + (1 - star t * t - t * star t)) =
        t + star t + (1 - star t * t - t * star t) := by
      simp only [star_add, star_sub, star_mul, star_star, star_one]; abel
    rw [this]; exact swap_sq h1 h2
  right := by
    have : star (t + star t + (1 - star t * t - t * star t)) =
        t + star t + (1 - star t * t - t * star t) := by
      simp only [star_add, star_sub, star_mul, star_star, star_one]; abel
    rw [this]; exact swap_sq h1 h2

theorem swapGate_apply_move {S : Finset ι} {hm h1 h2} {v : H}
    (a : star t v = 0) (b : star t (t v) = v) :
    (swapGate N S t hm h1 h2).U v = t v := by
  simp only [swapGate, _root_.add_apply, _root_.sub_apply,
    mul_apply_eq_comp, one_apply_eq_self, a, b, map_zero]
  abel

theorem swapGate_apply_fix {S : Finset ι} {hm h1 h2} {v : H}
    (a : star t v = 0) (b : t v = 0) :
    (swapGate N S t hm h1 h2).U v = v := by
  simp only [swapGate, _root_.add_apply, _root_.sub_apply,
    mul_apply_eq_comp, one_apply_eq_self, a, b, map_zero]
  abel
end Swap

/-- Commuting operators applied to a vector. -/
theorem comm_apply {A B : H →L[ℂ] H} (h : A * B = B * A) (v : H) : A (B v) = B (A v) := by
  simpa only [mul_apply_eq_comp] using congrArg (fun C : H →L[ℂ] H => C v) h

theorem mul_app {A B C : H →L[ℂ] H} (h : A * B = C) (v : H) : A (B v) = C v := by
  simpa only [mul_apply_eq_comp] using congrArg (fun D : H →L[ℂ] H => D v) h

theorem e_app (N : RegisterNet ι H) (i : ι) (k l m n : ℕ) (v : H) :
    N.e i k l (N.e i m n v) = if l = m then N.e i k n v else 0 := by
  rw [mul_app (N.e_mul i k l m n)]; split_ifs <;> simp

theorem e_kill (N : RegisterNet ι H) {i : ι} {v : H} (hv : N.e i 0 0 v = v) (k : ℕ) {l : ℕ}
    (hl : l ≠ 0) : N.e i k l v = 0 := by
  rw [← hv, e_app, if_neg hl]

/-- **FR.** Famille finie de projections orthogonales locales.
**EN.** Finite family of orthogonal local projections. -/
structure ProjFam (N : RegisterNet ι H) (I : Type*) [DecidableEq I] (R : Finset ι)
    (a : I → H →L[ℂ] H) : Prop where
  mem : ∀ i, a i ∈ N.loc R
  sa : ∀ i, star (a i) = a i
  mul : ∀ i j, a i * a j = if i = j then a i else 0

/-- **FR.** Famille finie de projections locales. **EN.** Finite family of local projections. -/
structure Targets (N : RegisterNet ι H) (I : Type*) (R : Finset ι)
    (a : I → H →L[ℂ] H) : Prop where
  mem : ∀ i, a i ∈ N.loc R
  sa : ∀ i, star (a i) = a i
  idem : ∀ i, a i * a i = a i

section Ctrl
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **FR.** Événement contrôlé `∑ᵢ aᵢ Lᵢ`. **EN.** Controlled event `∑ᵢ aᵢ Lᵢ`. -/
def ctrl {h : Hist N} {R₁ R₁' R₂ R₂' : Finset ι} {a a' L L' : I → H →L[ℂ] H}
    (ha : ProjFam N I R₁ a) (ha' : ProjFam N I R₁' a') (hL : Targets N I R₂ L)
    (hL' : Targets N I R₂' L') (d : Disjoint R₁ R₂) (d' : Disjoint R₁' R₂')
    (D : Disjoint (R₁ ∪ R₂) (R₁' ∪ R₂'))
    (c : ∀ i, a' i (L' i (state N h)) = a i (L i (state N h))) : Ev N h where
  S := R₁ ∪ R₂
  P := ∑ i, a i * L i
  mem := sum_mem fun i _ => mul_mem (N.mono Finset.subset_union_left (ha.mem i))
    (N.mono Finset.subset_union_right (hL.mem i))
  sa := by
    simp only [star_sum, star_mul, ha.sa, hL.sa]
    exact Finset.sum_congr rfl fun i _ => (N.comm d (ha.mem i) (hL.mem i)).symm
  idem := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [mul_assoc, ← mul_assoc (L i), ← N.comm d (ha.mem i) (hL.mem i), mul_assoc,
        hL.idem, ← mul_assoc, ha.mul, if_pos rfl]
    · intro j _ hj
      rw [mul_assoc, ← mul_assoc (L j), ← N.comm d (ha.mem i) (hL.mem j), mul_assoc,
        ← mul_assoc, ha.mul, if_neg hj, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  copy := by
    refine ⟨R₁' ∪ R₂', ∑ i, a' i * L' i, D, ?_, ?_, ?_, ?_⟩
    · exact sum_mem fun i _ => mul_mem (N.mono Finset.subset_union_left (ha'.mem i))
        (N.mono Finset.subset_union_right (hL'.mem i))
    · simp only [star_sum, star_mul, ha'.sa, hL'.sa]
      exact Finset.sum_congr rfl fun i _ => (N.comm d' (ha'.mem i) (hL'.mem i)).symm
    · simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [mul_assoc, ← mul_assoc (L' i), ← N.comm d' (ha'.mem i) (hL'.mem i), mul_assoc,
          hL'.idem, ← mul_assoc, ha'.mul, if_pos rfl]
      · intro j _ hj
        rw [mul_assoc, ← mul_assoc (L' j), ← N.comm d' (ha'.mem i) (hL'.mem j), mul_assoc,
          ← mul_assoc, ha'.mul, if_neg hj, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [_root_.sum_apply, mul_apply_eq_comp]
      exact Finset.sum_congr rfl fun i _ => c i

variable [Infinite ι]

theorem exists_fresh (R : Finset ι) : ∃ j, j ∉ R := Infinite.exists_notMem_finset R

/-- **FR.** Changement de partage. Le contrôle `a` sur `R₁` et sa copie `a'` sur `R₁'` ont les
mêmes composantes ; les cibles `L` sur `R₂` et `L'` sur `R₂'` aussi, sur chaque valeur du
contrôle. Alors `∑ aᵢLᵢ` et `∑ a'ᵢLᵢ` ont le même rang.
**EN.** Control switch. -/
theorem control_switch {le : Rel N} (pr : Principles N le) {h : Hist N}
    {R₁ R₁' R₂ R₂' : Finset ι} {a a' L L' : I → H →L[ℂ] H}
    (ha : ProjFam N I R₁ a) (ha' : ProjFam N I R₁' a') (hL : Targets N I R₂ L)
    (hL' : Targets N I R₂' L')
    (d11 : Disjoint R₁ R₁') (d12 : Disjoint R₁ R₂) (d12' : Disjoint R₁ R₂')
    (d1'2 : Disjoint R₁' R₂) (d1'2' : Disjoint R₁' R₂') (d22 : Disjoint R₂ R₂')
    (c1 : ∀ i, a i (state N h) = a' i (state N h))
    (c2 : ∀ i, L i (a i (state N h)) = L' i (a i (state N h)))
    (E F : Ev N h) (hES : E.S = R₁ ∪ R₂) (hEP : E.P = ∑ i, a i * L i)
    (hFS : F.S = R₁' ∪ R₂) (hFP : F.P = ∑ i, a' i * L i) : Eqv le E F := by
  classical
  set Ψ := state N h with hΨ
  have C1 := fun i j => N.comm d12 (ha.mem i) (hL.mem j)
  have C2 := fun i j => N.comm d12' (ha.mem i) (hL'.mem j)
  have C3 := fun i j => N.comm d1'2 (ha'.mem i) (hL.mem j)
  have C4 := fun i j => N.comm d1'2' (ha'.mem i) (hL'.mem j)
  -- miroir de F, sur R₁ ∪ R₂'
  let M : Ev N h := ctrl ha ha' hL' hL d12' d1'2
    (by dj)
    (fun i => by
      rw [comm_apply (C3 i i), comm_apply (C2 i i), ← hΨ, ← c1, c2])
  have FM : Eqv le F M := by
    refine corr_eqv pr F M ?_ ?_
    · rw [hFS]
      change Disjoint (R₁' ∪ R₂) (R₁ ∪ R₂')
      dj
    · rw [hFP]
      simp only [M, ctrl, _root_.sum_apply, mul_apply_eq_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [comm_apply (C3 i i), comm_apply (C2 i i), ← hΨ, ← c1, c2]
  -- registres vierges
  obtain ⟨j, hj⟩ := exists_fresh (R₁ ∪ R₁' ∪ R₂ ∪ R₂' ∪ sup N h)
  obtain ⟨k, hk⟩ := exists_fresh (insert j (R₁ ∪ R₁' ∪ R₂ ∪ R₂' ∪ sup N h))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hj hk
  obtain ⟨⟨⟨⟨j1, j1'⟩, j2⟩, j2'⟩, js⟩ := hj
  obtain ⟨kj, ⟨⟨⟨k1, k1'⟩, k2⟩, k2'⟩, ks⟩ := hk
  have bj : N.e j 0 0 Ψ = Ψ := blank_state N h js
  have bk : N.e k 0 0 Ψ = Ψ := blank_state N h ks
  let c : I → ℕ := fun i => (Fintype.equivFin I i : ℕ) + 1
  have cinj : ∀ i i', c i = c i' ↔ i = i' := fun i i' => by
    simp only [c, add_left_inj, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq]
  have c0 : ∀ i, c i ≠ 0 := fun i => Nat.succ_ne_zero _
  have Cjk : ∀ p q r s, N.e j p q * N.e k r s = N.e k r s * N.e j p q := fun p q r s =>
    N.comm (by simpa using Ne.symm kj) (N.e_mem j p q) (N.e_mem k r s)
  have Cj' : ∀ i p q, a' i * N.e j p q = N.e j p q * a' i := fun i p q =>
    N.comm (by simpa using j1') (ha'.mem i) (N.e_mem j p q)
  have Ck' : ∀ i p q, a' i * N.e k p q = N.e k p q * a' i := fun i p q =>
    N.comm (by simpa using k1') (ha'.mem i) (N.e_mem k p q)
  let T : I → H →L[ℂ] H := fun i => a' i * (N.e j (c i) 0 * N.e k (c i) 0)
  have Tst : ∀ i, star (T i) = a' i * (N.e j 0 (c i) * N.e k 0 (c i)) := fun i => by
    simp only [T, star_mul, N.e_star, ha'.sa]
    rw [← Cjk, mul_assoc, ← Ck', ← mul_assoc, ← Cj', mul_assoc]
  have TT : ∀ i i', T i * T i' = 0 := fun i i' => by
    have : T i * T i' = a' i * a' i' * (N.e j (c i) 0 * N.e j (c i') 0) *
        (N.e k (c i) 0 * N.e k (c i') 0) := by
      simp only [T]
      calc _ = a' i * N.e j (c i) 0 * (N.e k (c i) 0 * a' i') * N.e j (c i') 0 *
            N.e k (c i') 0 := by noncomm_ring
        _ = a' i * (N.e j (c i) 0 * a' i') * (N.e k (c i) 0 * N.e j (c i') 0) *
            N.e k (c i') 0 := by rw [← Ck']; noncomm_ring
        _ = _ := by rw [← Cj', ← Cjk]; noncomm_ring
    rw [this, N.e_mul, if_neg (Ne.symm (c0 i')), mul_zero, zero_mul]
  have TsT : ∀ i i', star (T i) * T i' =
      if i = i' then a' i * (N.e j 0 0 * N.e k 0 0) else 0 := fun i i' => by
    have : star (T i) * T i' = a' i * a' i' * (N.e j 0 (c i) * N.e j (c i') 0) *
        (N.e k 0 (c i) * N.e k (c i') 0) := by
      rw [Tst]; simp only [T]
      calc _ = a' i * N.e j 0 (c i) * (N.e k 0 (c i) * a' i') * N.e j (c i') 0 *
            N.e k (c i') 0 := by noncomm_ring
        _ = a' i * (N.e j 0 (c i) * a' i') * (N.e k 0 (c i) * N.e j (c i') 0) *
            N.e k (c i') 0 := by rw [← Ck']; noncomm_ring
        _ = _ := by rw [← Cj', ← Cjk]; noncomm_ring
    rw [this, ha'.mul, N.e_mul, N.e_mul]
    simp only [cinj]
    split_ifs <;> simp [mul_assoc]
  have TTT : ∀ i, T i * (a' i * (N.e j 0 0 * N.e k 0 0)) = T i := fun i => by
    have : T i * (a' i * (N.e j 0 0 * N.e k 0 0)) = a' i * a' i * (N.e j (c i) 0 * N.e j 0 0) *
        (N.e k (c i) 0 * N.e k 0 0) := by
      simp only [T]
      calc _ = a' i * N.e j (c i) 0 * (N.e k (c i) 0 * a' i) * N.e j 0 0 * N.e k 0 0 := by
            noncomm_ring
        _ = a' i * (N.e j (c i) 0 * a' i) * (N.e k (c i) 0 * N.e j 0 0) * N.e k 0 0 := by
            rw [← Ck']; noncomm_ring
        _ = _ := by rw [← Cj', ← Cjk]; noncomm_ring
    rw [this, ha'.mul, if_pos rfl, N.e_mul, if_pos rfl, N.e_mul, if_pos rfl, mul_assoc]
  let t : H →L[ℂ] H := ∑ i, T i
  have ht1 : t * t = 0 := by
    simp only [t, Finset.sum_mul, Finset.mul_sum, TT, Finset.sum_const_zero]
  have ht2 : t * star t * t = t := by
    simp only [t, star_sum]
    rw [mul_assoc, Finset.sum_mul (s := Finset.univ) (f := fun i => star (T i))]
    simp only [Finset.mul_sum, TsT, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_eq_single i, TTT]
    · intro i' _ hi'
      have : T i' * a' i = 0 := by
        simp only [T]
        rw [mul_assoc, mul_assoc, ← Ck', ← mul_assoc (N.e j _ _), ← Cj', mul_assoc,
          ← mul_assoc, ha'.mul, if_neg hi', zero_mul]
      rw [← mul_assoc, this, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have htm : t ∈ N.loc (R₁' ∪ {j, k}) := sum_mem fun i _ =>
    mul_mem (N.mono Finset.subset_union_left (ha'.mem i))
      (mul_mem (N.mono (by intro x; simp; tauto) (N.e_mem j _ _))
        (N.mono (by intro x; simp; tauto) (N.e_mem k _ _)))
  let g : Gate N := swapGate N (R₁' ∪ {j, k}) t htm ht1 ht2
  -- action sur les composantes
  have move : ∀ i, g.U (a' i Ψ) = a' i (N.e j (c i) 0 (N.e k (c i) 0 Ψ)) := fun i => by
    have h0 : star t (a' i Ψ) = 0 := by
      simp only [t, star_sum, Tst, _root_.sum_apply, mul_apply_eq_comp]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [← comm_apply (Ck' i _ _), e_kill N bk _ (c0 m)]; simp
    have h1 : t (a' i Ψ) = T i Ψ := by
      simp only [t, _root_.sum_apply]
      rw [Finset.sum_eq_single i]
      · simp only [T, mul_apply_eq_comp]
        rw [← comm_apply (Ck' i _ _), ← comm_apply (Cj' i _ _), mul_app (ha'.mul i i), if_pos rfl]
      · intro m _ hm
        simp only [T, mul_apply_eq_comp]
        rw [← comm_apply (Ck' i _ _), ← comm_apply (Cj' i _ _), mul_app (ha'.mul m i), if_neg hm]
        simp
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h2 : star t (T i Ψ) = a' i Ψ := by
      simp only [t, star_sum, _root_.sum_apply]
      rw [Finset.sum_eq_single i]
      · rw [mul_app (TsT i i), if_pos rfl]
        simp only [mul_apply_eq_comp, bk, bj]
      · intro m _ hm
        rw [mul_app (TsT m i), if_neg hm]; simp
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [show g.U = (swapGate N (R₁' ∪ {j, k}) t htm ht1 ht2).U from rfl,
      swapGate_apply_move h0 (by rw [h1, h2]), h1]
    simp only [T, mul_apply_eq_comp]
  let Φ := state N (g :: h)
  have hΦ : Φ = g.U Ψ := rfl
  -- a i Φ = |c i⟩⟨c i|_j Φ = |c i⟩⟨c i|_k Φ
  have dg1 : Disjoint R₁ (R₁' ∪ {j, k}) := by
    dj
  have dg2 : Disjoint R₂ (R₁' ∪ {j, k}) := by
    dj
  have dg2' : Disjoint R₂' (R₁' ∪ {j, k}) := by
    dj
  have aΦ : ∀ i, a i Φ = a' i (N.e j (c i) 0 (N.e k (c i) 0 Ψ)) := fun i => by
    rw [hΦ, comm_apply (N.comm dg1 (ha.mem i) g.mem), c1, move]
  have sumT : Φ = ∑ m, T m Ψ + (Ψ - ∑ m, a' m Ψ) := by
    have e1 : Ψ = ∑ m, a' m Ψ + (Ψ - ∑ m, a' m Ψ) := by abel
    have e2 : g.U (Ψ - ∑ m, a' m Ψ) = Ψ - ∑ m, a' m Ψ := by
      refine swapGate_apply_fix ?_ ?_
      · simp only [t, star_sum, Tst, _root_.sum_apply, mul_apply_eq_comp]
        refine Finset.sum_eq_zero fun m _ => ?_
        have : N.e k 0 (c m) (Ψ - ∑ m, a' m Ψ) = 0 := by
          rw [map_sub, map_sum, e_kill N bk _ (c0 m), zero_sub, neg_eq_zero]
          exact Finset.sum_eq_zero fun i _ => by
            rw [← comm_apply (Ck' i _ _), e_kill N bk _ (c0 m), map_zero]
        rw [this]; simp
      · simp only [t, _root_.sum_apply]
        refine Finset.sum_eq_zero fun m _ => ?_
        have hz : a' m (Ψ - ∑ m, a' m Ψ) = 0 := by
          rw [map_sub, map_sum, Finset.sum_eq_single m, mul_app (ha'.mul m m), if_pos rfl, sub_self]
          · intro i _ hi; rw [mul_app (ha'.mul m i), if_neg (Ne.symm hi)]; simp
          · intro hi; exact absurd (Finset.mem_univ m) hi
        simp only [T, mul_apply_eq_comp]
        rw [comm_apply (Cj' m _ _), comm_apply (Ck' m _ _), hz]; simp
    calc Φ = g.U (∑ m, a' m Ψ + (Ψ - ∑ m, a' m Ψ)) := by rw [← e1]; rfl
      _ = _ := by
        rw [map_add, e2, map_sum]
        simp only [move, T, mul_apply_eq_comp]
  have resid : ∀ (s : ι) , N.e s 0 0 Ψ = Ψ → (∀ i p q, a' i * N.e s p q = N.e s p q * a' i) →
      ∀ i, N.e s (c i) (c i) (Ψ - ∑ m, a' m Ψ) = 0 := fun s bs Cs i => by
    rw [map_sub, map_sum, e_kill N bs _ (c0 i), zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun m _ => by
      rw [← comm_apply (Cs m _ _), e_kill N bs _ (c0 i), map_zero]
  have jΦ : ∀ i, N.e j (c i) (c i) Φ = a i Φ := fun i => by
    rw [aΦ, sumT, map_add, resid j bj Cj', add_zero, map_sum, Finset.sum_eq_single i]
    · simp only [T, mul_apply_eq_comp]
      rw [← comm_apply (Cj' i _ _), e_app, if_pos rfl]
    · intro m _ hm
      simp only [T, mul_apply_eq_comp]
      rw [← comm_apply (Cj' m _ _), e_app, if_neg (by rw [cinj]; exact Ne.symm hm), map_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have kΦ : ∀ i, N.e k (c i) (c i) Φ = a i Φ := fun i => by
    rw [aΦ, sumT, map_add, resid k bk Ck', add_zero, map_sum, Finset.sum_eq_single i]
    · simp only [T, mul_apply_eq_comp]
      rw [← comm_apply (Ck' i _ _), ← comm_apply (Cjk _ _ _ _), e_app, if_pos rfl]
    · intro m _ hm
      simp only [T, mul_apply_eq_comp]
      rw [← comm_apply (Ck' m _ _), ← comm_apply (Cjk _ _ _ _), e_app,
        if_neg (by rw [cinj]; exact Ne.symm hm)]; simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have LΦ : ∀ i, L i (a i Φ) = L' i (a i Φ) := fun i => by
    rw [hΦ, comm_apply (N.comm dg1 (ha.mem i) g.mem), comm_apply (N.comm dg2 (hL.mem i) g.mem),
      comm_apply (N.comm dg2' (hL'.mem i) g.mem), c2]
  have fam : ∀ s, ProjFam N I {s} (fun i => N.e s (c i) (c i)) := fun s =>
    ⟨fun i => N.e_mem s _ _, fun i => N.e_star s _ _, fun i i' => by
      rw [N.e_mul]; simp only [cinj]; split_ifs with h
      · rw [h]
      · rfl⟩
  have Cj2 : ∀ i m, N.e j (c i) (c i) * L m = L m * N.e j (c i) (c i) := fun i m =>
    N.comm (by simpa using j2) (N.e_mem j _ _) (hL.mem m)
  have Cj2' : ∀ i m, N.e j (c i) (c i) * L' m = L' m * N.e j (c i) (c i) := fun i m =>
    N.comm (by simpa using j2') (N.e_mem j _ _) (hL'.mem m)
  have Ck2 : ∀ i m, N.e k (c i) (c i) * L m = L m * N.e k (c i) (c i) := fun i m =>
    N.comm (by simpa using k2) (N.e_mem k _ _) (hL.mem m)
  let G : Ev N (g :: h) := ctrl (fam j) (fam k) hL' hL (by simpa using j2') (by simpa using k2)
    (by dj)
    (fun i => by
      change N.e k (c i) (c i) (L i Φ) = N.e j (c i) (c i) (L' i Φ)
      rw [comm_apply (Ck2 i i), comm_apply (Cj2' i i), kΦ, jΦ, LΦ])
  let K : Ev N (g :: h) := ctrl (fam k) (fam j) hL hL' (by simpa using k2) (by simpa using j2')
    (by dj)
    (fun i => by
      change N.e j (c i) (c i) (L' i Φ) = N.e k (c i) (c i) (L i Φ)
      rw [comm_apply (Ck2 i i), comm_apply (Cj2' i i), kΦ, jΦ, LΦ])
  have dE : Disjoint g.S E.S := by
    rw [hES]; exact (Finset.disjoint_union_left.2 ⟨dg1, dg2⟩).symm
  have dM : Disjoint g.S M.S := (Finset.disjoint_union_left.2 ⟨dg1, dg2'⟩).symm
  have s1 := extend_eqv pr g E dE
  have s5 := extend_eqv pr g M dM
  have s2 : Eqv le (E.extend g dE) G := by
    refine corr_eqv pr _ _ ?_ ?_
    · change Disjoint E.S ({j} ∪ R₂')
      rw [hES]; dj
    · change E.P Φ = (∑ i, N.e j (c i) (c i) * L' i) Φ
      rw [hEP]
      simp only [_root_.sum_apply, mul_apply_eq_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [comm_apply (C1 i i), comm_apply (Cj2' i i), jΦ, LΦ]
  have s3 : Eqv le G K := by
    refine corr_eqv pr _ _ ?_ ?_
    · change Disjoint ({j} ∪ R₂') ({k} ∪ R₂)
      dj
    · change (∑ i, N.e j (c i) (c i) * L' i) Φ = (∑ i, N.e k (c i) (c i) * L i) Φ
      simp only [_root_.sum_apply, mul_apply_eq_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [comm_apply (Ck2 i i), comm_apply (Cj2' i i), jΦ, kΦ, LΦ]
  have s4 : Eqv le K (M.extend g dM) := by
    refine corr_eqv pr _ _ ?_ ?_
    · change Disjoint ({k} ∪ R₂) (R₁ ∪ R₂')
      dj
    · change (∑ i, N.e k (c i) (c i) * L i) Φ = (∑ i, a i * L' i) Φ
      simp only [_root_.sum_apply, mul_apply_eq_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [comm_apply (Ck2 i i), comm_apply (C2 i i), kΦ, LΦ]
  exact ((((s1.trans' pr s2).trans' pr s3).trans' pr s4).trans' pr (s5.symm' pr)).trans' pr
    (FM.symm' pr)
end Ctrl

end EverettianProbability.OrdinalBorn
