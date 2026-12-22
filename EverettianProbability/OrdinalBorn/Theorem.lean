import EverettianProbability.OrdinalBorn.Main

/-!
**FR.** Énoncé final. Deux événements copiables quelconques d'une même histoire,
sur des régions éventuellement chevauchantes, sont strictement classés selon
leurs poids dès que ceux-ci diffèrent. Les prémisses sont exactement T, C, L et D.

**EN.** Final statement. Any two copyable events of one history, on possibly
overlapping regions, are strictly ranked by their weights as soon as these
differ. The premises are exactly T, C, L and D.
-/

set_option linter.unusedSectionVars false

noncomputable section

open scoped InnerProductSpace

namespace EverettianProbability.OrdinalBorn

variable {ι H : Type*} [DecidableEq ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N : RegisterNet ι H} {le : Rel N}

theorem inner_self_sq (v : H) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

theorem norm_sq_star {A : H →L[ℂ] H} (v : H) : ((‖A v‖ ^ 2 : ℝ) : ℂ) = ⟪v, (star A * A) v⟫_ℂ := by
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_sq]

theorem norm_raise {i : ι} {v : H} (hv : N.e i 0 0 v = v) (k : ℕ) : ‖N.e i k 0 v‖ = ‖v‖ := by
  have h1 := norm_sq_star (A := N.e i k 0) v
  rw [N.e_star, N.e_mul, if_pos rfl, hv, inner_self_sq] at h1
  have h2 : ‖N.e i k 0 v‖ ^ 2 = ‖v‖ ^ 2 := Complex.ofReal_injective h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

theorem state_norm (h : Hist N) : ‖state N h‖ = 1 := by
  induction h with
  | nil => exact N.Ω_norm
  | cons g h ih =>
    have h1 := norm_sq_star (A := g.U) (state N h)
    rw [g.left, one_apply_eq_self, inner_self_sq, ih] at h1
    have h2 : ‖g.U (state N h)‖ ^ 2 = 1 ^ 2 := Complex.ofReal_injective h1
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h2

/-- Pythagoras for a projection. -/
theorem proj_pyth {P : H →L[ℂ] H} (s : star P = P) (i : P * P = P) (v : H) :
    ‖P v‖ ^ 2 + ‖(1 - P) v‖ ^ 2 = ‖v‖ ^ 2 := by
  have h1 := norm_sq_star (A := P) v
  have h2 := norm_sq_star (A := 1 - P) v
  have e : star (1 - P) * (1 - P) = 1 - P := by
    rw [star_sub, star_one, s, sub_mul, mul_sub, mul_sub, i]; simp
  rw [s, i] at h1
  have e2 : (1 - P) v = v - P v := rfl
  rw [e] at h2
  nth_rewrite 2 [e2] at h2
  rw [inner_sub_right, ← h1, inner_self_sq, ← Complex.ofReal_sub] at h2
  have : ‖(1 - P) v‖ ^ 2 = ‖v‖ ^ 2 - ‖P v‖ ^ 2 := Complex.ofReal_injective h2
  linarith

/-- **FR.** Les prémisses sont satisfaites par l'ordre des poids.
**EN.** The premises hold for the order of weights. -/
theorem weightOrder_principles (N : RegisterNet ι H) :
    Principles N (fun {h h'} (E : Ev N h) (F : Ev N h') =>
      ‖E.P (state N h)‖ ≤ ‖F.P (state N h')‖) where
  trans _ _ _ := le_trans
  corr E F _ e := by rw [e]
  loc_fwd {h} g E F _ hP d := by
    have hS := comm_apply (N.comm d g.mem E.mem) (state N h)
    have : F.P (state N (g :: h)) = g.U (E.P (state N h)) := by rw [hP]; exact hS.symm
    rw [this]
    have h1 := norm_sq_star (A := g.U) (E.P (state N h))
    rw [g.left, one_apply_eq_self, inner_self_sq] at h1
    have h2 : ‖g.U (E.P (state N h))‖ ^ 2 = ‖E.P (state N h)‖ ^ 2 := Complex.ofReal_injective h1
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2).ge
  loc_bwd {h} g E F _ hP d := by
    have hS := comm_apply (N.comm d g.mem E.mem) (state N h)
    have : F.P (state N (g :: h)) = g.U (E.P (state N h)) := by rw [hP]; exact hS.symm
    rw [this]
    have h1 := norm_sq_star (A := g.U) (E.P (state N h))
    rw [g.left, one_apply_eq_self, inner_self_sq] at h1
    have h2 : ‖g.U (E.P (state N h))‖ ^ 2 = ‖E.P (state N h)‖ ^ 2 := Complex.ofReal_injective h1
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2).le
  dom {h} E F _ hFE hne := by
    have h1 := proj_pyth E.sa E.idem (F.P (state N h))
    have e1 : E.P * F.P = E.P := by
      have := congrArg star hFE; rwa [star_mul, E.sa, F.sa] at this
    have e2 : (1 - E.P) * F.P = F.P - E.P := by rw [sub_mul, one_mul, e1]
    rw [mul_app e1, mul_app e2] at h1
    have h3 : 0 < ‖(F.P - E.P) (state N h)‖ := norm_pos_iff.2 hne
    have : ‖E.P (state N h)‖ < ‖F.P (state N h)‖ :=
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by nlinarith)
    exact ⟨this.le, not_le.2 this⟩

/-- **FR.** La relation totale viole D. **EN.** The total relation violates D. -/
theorem totalRelation_not_principles [Infinite ι] (N : RegisterNet ι H) :
    ¬ Principles N (fun {h h'} (_ : Ev N h) (_ : Ev N h') => True) := by
  intro pr
  obtain ⟨i, _⟩ := exists_fresh (∅ : Finset ι)
  obtain ⟨j, hj⟩ := exists_fresh ({i} : Finset ι)
  have d : Disjoint ({i} : Finset ι) {j} := by
    rw [Finset.disjoint_singleton]; rintro rfl; simp at hj
  let E : Ev N [] := ⟨{i}, 0, zero_mem _, star_zero _, zero_mul _, {j}, 0, d, zero_mem _,
    star_zero _, zero_mul _, rfl⟩
  let F : Ev N [] := ⟨{i}, 1, one_mem _, star_one _, one_mul _, {j}, 1, d, one_mem _,
    star_one _, one_mul _, rfl⟩
  refine (pr.dom E F rfl (mul_zero _) ?_).2 trivial
  change ((1 : H →L[ℂ] H) - 0) N.Ω ≠ 0
  rw [sub_zero, one_apply_eq_self]
  intro e; have := N.Ω_norm; rw [e] at this; simp at this

variable [Infinite ι]

/-- A fresh copied bit of weight `s`. -/
structure Bit (h : Hist N) (s : ℝ) (b b' : ι) where
  g : Gate N
  gS : g.S = {b, b'}
  x1 : ∀ q, N.e b q 1 (state N (g :: h)) = (√s : ℂ) • N.e b q 0 (N.e b' 1 0 (state N h))
  x2 : ∀ q, N.e b q 2 (state N (g :: h)) = (√(1 - s) : ℂ) • N.e b q 0 (N.e b' 2 0 (state N h))
  y1 : ∀ q, N.e b' q 1 (state N (g :: h)) = (√s : ℂ) • N.e b 1 0 (N.e b' q 0 (state N h))
  y2 : ∀ q, N.e b' q 2 (state N (g :: h)) = (√(1 - s) : ℂ) • N.e b 2 0 (N.e b' q 0 (state N h))
  tot : state N (g :: h) = N.e b 1 1 (state N (g :: h)) + N.e b 2 2 (state N (g :: h))

theorem exists_bit (h : Hist N) {s : ℝ} (s0 : 0 < s) (s1 : s < 1) {b b' : ι} (bb : b ≠ b')
    (hb : b ∉ sup N h) (hb' : b' ∉ sup N h) : Nonempty (Bit h s b b') := by
  let p : Fin 3 → H →L[ℂ] H := fun x => if x = 0 then 1 else 0
  have hp : ProjFam N (Fin 3) ∅ p := by
    refine ⟨fun x => ?_, fun x => ?_, fun x y => ?_⟩
    · simp only [p]; split_ifs; exacts [one_mem _, zero_mem _]
    · simp only [p]; split_ifs; exacts [star_one _, star_zero _]
    · fin_cases x <;> fin_cases y <;> simp [p]
  obtain ⟨X⟩ := exists_refined h hp hp (by simp) (fun _ => rfl) (T := Fin 4)
    ![0, 0, 1, 2] ![√s, √(1 - s), 1, 1] (by
      intro x
      have a := Real.mul_self_sqrt s0.le
      have b := Real.mul_self_sqrt (sub_pos.2 s1).le
      fin_cases x <;> simp [Fin.sum_univ_four, a, b])
    (fun n => (n : ℕ) + 1) (fun _ _ e => Fin.ext (Nat.succ_injective e)) (fun _ => Nat.succ_ne_zero _)
    bb (by simpa using hb) (by simpa using hb')
  refine ⟨⟨X.g, by rw [X.gS]; simp, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, ?_⟩⟩
  · simpa [p] using X.r1 q 0
  · simpa [p] using X.r1 q 1
  · simpa [p] using X.r2 q 0
  · simpa [p] using X.r2 q 1
  · simpa [p, Fin.sum_univ_four] using X.mv 0

/-- The event « bit = 1 ». -/
def Bit.ev {h : Hist N} {s : ℝ} {b b' : ι} (B : Bit h s b b') (bb : b ≠ b') : Ev N (B.g :: h) where
  S := {b}
  P := N.e b 1 1
  mem := N.e_mem _ _ _
  sa := N.e_star _ _ _
  idem := by rw [N.e_mul, if_pos rfl]
  copy := ⟨{b'}, N.e b' 1 1, by simpa using bb, N.e_mem _ _ _, N.e_star _ _ _,
    by rw [N.e_mul, if_pos rfl], by rw [B.x1, B.y1]⟩

private theorem fam_bit {S : Finset ι} {b : ι} (hb : b ∉ S) {P : H →L[ℂ] H} (hP : P ∈ N.loc S)
    (sa : star P = P) (idem : P * P = P) : ProjFam N (Fin 3) (S ∪ {b})
      ![P * N.e b 2 2, (1 - P) * N.e b 1 1, P * N.e b 1 1] := by
  have dS : Disjoint S {b} := by simpa using hb
  have h1 : (1 - P) ∈ N.loc S := sub_mem (one_mem _) hP
  have s1 : star (1 - P) = 1 - P := by rw [star_sub, star_one, sa]
  have i1 : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, mul_sub, mul_sub, idem]; simp
  have z1 : P * (1 - P) = 0 := by rw [mul_sub, idem, mul_one, sub_self]
  have z2 : (1 - P) * P = 0 := by rw [sub_mul, idem, one_mul, sub_self]
  have M : ∀ X ∈ N.loc S, ∀ k, X * N.e b k k ∈ N.loc (S ∪ {b}) := fun X hX k =>
    mul_mem (N.mono Finset.subset_union_left hX) (N.mono Finset.subset_union_right (N.e_mem _ _ _))
  have St : ∀ X ∈ N.loc S, star X = X → ∀ k, star (X * N.e b k k) = X * N.e b k k :=
    fun X hX e k => by rw [star_mul, N.e_star, e, N.comm dS hX (N.e_mem _ _ _)]
  have Mu : ∀ X, ∀ Y ∈ N.loc S, ∀ k l, X * N.e b k k * (Y * N.e b l l) =
      X * Y * (N.e b k k * N.e b l l) := fun X Y hY k l => by
    calc _ = X * (N.e b k k * Y) * N.e b l l := by noncomm_ring
      _ = _ := by rw [← N.comm dS hY (N.e_mem _ _ _)]; noncomm_ring
  refine ⟨fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · fin_cases x; exacts [M _ hP _, M _ h1 _, M _ hP _]
  · fin_cases x; exacts [St _ hP sa _, St _ h1 s1 _, St _ hP sa _]
  · fin_cases x <;> fin_cases y <;>
      simp [Mu _ _ hP, Mu _ _ h1, N.e_mul, idem, i1, z1, z2]

theorem Lt_bit (pr : Principles N le) {h : Hist N} (E : Ev N h) {s : ℝ} (s0 : 0 < s) (s1 : s < 1)
    {b b' : ι} (bb : b ≠ b') (B : Bit h s b b') {T : Finset ι} {Q : H →L[ℂ] H} (dT : Disjoint E.S T)
    (hQ : Q ∈ N.loc T) (sQ : star Q = Q) (iQ : Q * Q = Q) (cQ : Q (state N h) = E.P (state N h))
    (hb : b ∉ E.S ∪ T ∪ sup N h) (hb' : b' ∉ E.S ∪ T ∪ sup N h) :
    (‖E.P (state N h)‖ ^ 2 < s → Lt le E (B.ev bb)) ∧
    (s < ‖E.P (state N h)‖ ^ 2 → Lt le (B.ev bb) E) := by
  set Ψ := state N h with hΨ
  set Φ := state N (B.g :: h) with hΦ
  simp only [Finset.mem_union, not_or] at hb hb'
  have hp := fam_bit hb.1.1 E.mem E.sa E.idem
  have hp' := fam_bit hb'.1.2 hQ sQ iQ
  set p := ![E.P * N.e b 2 2, (1 - E.P) * N.e b 1 1, E.P * N.e b 1 1] with hpdef
  set p' := ![Q * N.e b' 2 2, (1 - Q) * N.e b' 1 1, Q * N.e b' 1 1] with hp'def
  have dd : Disjoint (E.S ∪ {b}) (T ∪ {b'}) := by
    have k1 := hb.1.2
    have k2 := hb'.1.1
    dj
  have cE : ∀ X, X ∈ N.loc E.S → ∀ k l v, X (N.e b k l v) = N.e b k l (X v) := fun X hX k l v =>
    comm_apply (N.comm (by simpa using hb.1.1) hX (N.e_mem _ _ _)) v
  have cE' : ∀ X, X ∈ N.loc E.S → ∀ k l v, X (N.e b' k l v) = N.e b' k l (X v) := fun X hX k l v =>
    comm_apply (N.comm (by simpa using hb'.1.1) hX (N.e_mem _ _ _)) v
  have cT : ∀ X, X ∈ N.loc T → ∀ k l v, X (N.e b k l v) = N.e b k l (X v) := fun X hX k l v =>
    comm_apply (N.comm (by simpa using hb.1.2) hX (N.e_mem _ _ _)) v
  have cT' : ∀ X, X ∈ N.loc T → ∀ k l v, X (N.e b' k l v) = N.e b' k l (X v) := fun X hX k l v =>
    comm_apply (N.comm (by simpa using hb'.1.2) hX (N.e_mem _ _ _)) v
  have mE : (1 - E.P) ∈ N.loc E.S := sub_mem (one_mem _) E.mem
  have mQ : (1 - Q) ∈ N.loc T := sub_mem (one_mem _) hQ
  have c1 : (1 - Q) Ψ = (1 - E.P) Ψ := by
    simp only [_root_.sub_apply, cQ]
  have v0 : p 0 Φ = (√(1 - s) : ℂ) • N.e b 2 0 (N.e b' 2 0 (E.P Ψ)) := by
    change (E.P * N.e b 2 2) Φ = _
    rw [mul_apply_eq_comp, hΦ, B.x2, map_smul, cE _ E.mem, cE' _ E.mem]
  have v1 : p 1 Φ = (√s : ℂ) • N.e b 1 0 (N.e b' 1 0 ((1 - E.P) Ψ)) := by
    change ((1 - E.P) * N.e b 1 1) Φ = _
    rw [mul_apply_eq_comp, hΦ, B.x1, map_smul, cE _ mE, cE' _ mE]
  have v2 : p 2 Φ = (√s : ℂ) • N.e b 1 0 (N.e b' 1 0 (E.P Ψ)) := by
    change (E.P * N.e b 1 1) Φ = _
    rw [mul_apply_eq_comp, hΦ, B.x1, map_smul, cE _ E.mem, cE' _ E.mem]
  have hpp : ∀ x, p x Φ = p' x Φ := by
    intro x; fin_cases x
    · refine v0.trans ?_
      change _ = (Q * N.e b' 2 2) Φ
      rw [mul_apply_eq_comp, hΦ, B.y2, map_smul, cT _ hQ, cT' _ hQ, cQ]
    · refine v1.trans ?_
      change _ = ((1 - Q) * N.e b' 1 1) Φ
      rw [mul_apply_eq_comp, hΦ, B.y1, map_smul, cT _ mQ, cT' _ mQ, c1]
    · refine v2.trans ?_
      change _ = (Q * N.e b' 1 1) Φ
      rw [mul_apply_eq_comp, hΦ, B.y1, map_smul, cT _ hQ, cT' _ hQ, cQ]
  have nrm : ∀ X ∈ N.loc E.S, ∀ k l, ‖N.e b k 0 (N.e b' l 0 (X Ψ))‖ = ‖X Ψ‖ := fun X hX k l => by
    have a1 : N.e b' 0 0 (X Ψ) = X Ψ := blank_of_local hX hb'.1.1 hb'.2
    have a2 : N.e b 0 0 (N.e b' l 0 (X Ψ)) = N.e b' l 0 (X Ψ) := by
      rw [comm_apply (N.comm (S := {b}) (T := {b'}) (by simpa using bb) (N.e_mem _ _ _)
        (N.e_mem _ _ _)), blank_of_local hX hb.1.1 hb.2]
    rw [norm_raise a2, norm_raise a1]
  have n0 : ‖p 0 Φ‖ ^ 2 = (1 - s) * ‖E.P Ψ‖ ^ 2 := by
    rw [v0, norm_smul, nrm _ E.mem, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (sub_pos.2 s1).le]
  have n1 : ‖p 1 Φ‖ ^ 2 = s * (1 - ‖E.P Ψ‖ ^ 2) := by
    have py := proj_pyth E.sa E.idem Ψ
    rw [hΨ, state_norm, ← hΨ] at py
    rw [v1, norm_smul, nrm _ mE, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt s0.le]
    congr 1; linarith
  obtain ⟨X0, X0S, X0P⟩ := fam3_isEv hp hp' dd hpp 0 2 (by decide)
  obtain ⟨X1, X1S, X1P⟩ := fam3_isEv hp hp' dd hpp 1 2 (by decide)
  obtain ⟨Y0, Y0S, Y0P⟩ := fam3_isEv hp' hp dd.symm (fun x => (hpp x).symm) 0 2 (by decide)
  obtain ⟨Y1, Y1S, Y1P⟩ := fam3_isEv hp' hp dd.symm (fun x => (hpp x).symm) 1 2 (by decide)
  have e0 : (p 0 + p 2) Φ = E.P Φ := by
    have t := congrArg E.P B.tot
    rw [map_add] at t
    change (E.P * N.e b 2 2 + E.P * N.e b 1 1) Φ = _
    rw [_root_.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      add_comm]
    exact t.symm
  have e1 : (p 1 + p 2) Φ = N.e b 1 1 Φ := by
    change ((1 - E.P) * N.e b 1 1 + E.P * N.e b 1 1) Φ = _
    rw [← add_mul, sub_add_cancel, one_mul]
  have dE : Disjoint B.g.S E.S := by
    rw [B.gS]; simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨hb.1.1, hb'.1.1⟩
  have q1 := extend_eqv pr B.g E dE
  have q2 : Eqv le (E.extend B.g dE) Y0 := corr_eqv pr _ _ (by
      change Disjoint E.S Y0.S; rw [Y0S, Finset.disjoint_union_right]
      exact ⟨dT, by simpa using hb'.1.1⟩) (by
      change E.P Φ = Y0.P Φ
      rw [Y0P, ← e0]; simp only [_root_.add_apply, hpp])
  have q3 : Eqv le Y0 X0 := corr_eqv pr _ _ (by rw [Y0S, X0S]; exact dd.symm) (by
      rw [Y0P, X0P]; simp only [_root_.add_apply]; rw [← hpp, ← hpp])
  have q4 : Eqv le (B.ev bb) Y1 := corr_eqv pr _ _ (by
      change Disjoint {b} Y1.S; rw [Y1S, Finset.disjoint_singleton_left]
      simp only [Finset.mem_union, Finset.mem_singleton, not_or]; exact ⟨hb.1.2, bb⟩) (by
      change N.e b 1 1 Φ = Y1.P Φ
      rw [Y1P, ← e1]; simp only [_root_.add_apply, hpp])
  have q5 : Eqv le Y1 X1 := corr_eqv pr _ _ (by rw [Y1S, X1S]; exact dd.symm) (by
      rw [Y1P, X1P]; simp only [_root_.add_apply]; rw [← hpp, ← hpp])
  have EX := (q1.trans' pr q2).trans' pr q3
  have BX := q4.trans' pr q5
  constructor
  · intro hs
    have := family_lt pr hp hp' dd hpp (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by
      rw [n0, n1]; nlinarith)) X0 X1 X0S X0P X1S X1P
    exact (EX.lt pr this).eqv pr (BX.symm' pr)
  · intro hs
    let σ : Fin 3 → Fin 3 := ![1, 0, 2]
    have σi : Function.Injective σ := by decide
    have sw : ∀ {S : Finset ι} {p : Fin 3 → H →L[ℂ] H}, ProjFam N (Fin 3) S p →
        ProjFam N (Fin 3) S (fun x => p (σ x)) := fun hp =>
      ⟨fun _ => hp.mem _, fun _ => hp.sa _, fun x y => by rw [hp.mul]; simp only [σi.eq_iff]⟩
    have := family_lt pr (sw hp) (sw hp') dd (fun x => hpp (σ x))
      (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by
        change ‖p 1 Φ‖ ^ 2 < ‖p 0 Φ‖ ^ 2; rw [n0, n1]; nlinarith)) X1 X0 X1S X1P X0S X0P
    exact (BX.lt pr this).eqv pr (EX.symm' pr)

/-- **FR.** Théorème ordinal. **EN.** Ordinal theorem. -/
theorem ordinal_born (pr : Principles N le) {h : Hist N} (E F : Ev N h)
    (hlt : ‖E.P (state N h)‖ < ‖F.P (state N h)‖) : le E F ∧ ¬ le F E := by
  obtain ⟨T, Q, dT, hQ, sQ, iQ, cQ⟩ := E.copy
  obtain ⟨T', Q', dT', hQ', sQ', iQ', cQ'⟩ := F.copy
  let a := ‖E.P (state N h)‖ ^ 2
  let c := ‖F.P (state N h)‖ ^ 2
  have hac : a < c := pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
  have ha : 0 ≤ a := by positivity
  have hc1 : c ≤ 1 := by
    have := proj_pyth F.sa F.idem (state N h)
    rw [state_norm] at this
    have h2 := sq_nonneg ‖(1 - F.P) (state N h)‖
    simp only [c]; linarith
  obtain ⟨b, hb⟩ := exists_fresh (E.S ∪ T ∪ sup N h ∪ (F.S ∪ T' ∪ sup N h))
  obtain ⟨b', hb'⟩ := exists_fresh (insert b (E.S ∪ T ∪ sup N h ∪ (F.S ∪ T' ∪ sup N h)))
  rw [Finset.mem_insert, not_or, Finset.mem_union, not_or] at hb'
  rw [Finset.mem_union, not_or] at hb
  have bb : b ≠ b' := Ne.symm hb'.1
  have s0 : 0 < (a + c) / 2 := by linarith
  have s1 : (a + c) / 2 < 1 := by linarith
  have hs : ∀ {x : ι}, x ∉ E.S ∪ T ∪ sup N h → x ∉ sup N h := fun hx hx' =>
    hx (Finset.mem_union_right _ hx')
  obtain ⟨B⟩ := exists_bit h s0 s1 bb (hs hb.1) (hs hb'.2.1)
  have k1 := (Lt_bit pr E s0 s1 bb B dT hQ sQ iQ cQ hb.1 hb'.2.1).1 (by change a < _; linarith)
  have k2 := (Lt_bit pr F s0 s1 bb B dT' hQ' sQ' iQ' cQ' hb.2 hb'.2.2).2 (by change _ < c; linarith)
  exact k1.trans' pr k2

/-- **FR.** Contraposée : tout classement admis respecte les poids.
**EN.** Contrapositive: every admitted comparison respects the weights. -/
theorem weight_le_of_le (pr : Principles N le) {h : Hist N} (E F : Ev N h) (hle : le E F) :
    ‖E.P (state N h)‖ ≤ ‖F.P (state N h)‖ :=
  not_lt.1 fun hlt => (ordinal_born pr F E hlt).2 hle

end EverettianProbability.OrdinalBorn
