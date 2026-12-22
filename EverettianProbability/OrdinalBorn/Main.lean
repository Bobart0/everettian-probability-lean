import EverettianProbability.OrdinalBorn.Rotation

/-!
**FR.** Théorème ordinal. Sous T, C, L et D, à une même histoire, un événement
copiable de poids strictement plus petit est strictement moins attendu. Le
théorème ne fixe que l'ordre : ni les égalités de poids ni l'échelle.

**EN.** Ordinal theorem. Under T, C, L and D, at one history, a copyable event
of strictly smaller weight ranks strictly lower. The theorem fixes only the
order: neither equal-weight ties nor the scale.
-/

set_option linter.unusedSectionVars false

noncomputable section

open scoped InnerProductSpace
open Matrix

namespace EverettianProbability.OrdinalBorn

variable {ι H : Type*} [DecidableEq ι] [Infinite ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N : RegisterNet ι H} {le : Rel N}

theorem blank_of_local {h : Hist N} {T : Finset ι} {X : H →L[ℂ] H} (hX : X ∈ N.loc T) {i : ι}
    (hT : i ∉ T) (hi : i ∉ sup N h) : N.e i 0 0 (X (state N h)) = X (state N h) := by
  rw [comm_apply (N.comm (by simpa using hT) (N.e_mem _ _ _) hX), blank_state N h hi]

/-- Outcome of the distant refinement gate. -/
structure Refined (h : Hist N) {S S' : Finset ι} (p p' : Fin 3 → H →L[ℂ] H) {T : Type}
    [Fintype T] [DecidableEq T] (own : T → Fin 3) (amp : T → ℝ) (c : T → ℕ) (n₁ n₂ : ι) where
  g : Gate N
  gS : g.S = S' ∪ {n₁, n₂}
  r1 : ∀ q n, N.e n₁ q (c n) (state N (g :: h)) =
    (amp n : ℂ) • N.e n₁ q 0 (N.e n₂ (c n) 0 (p' (own n) (state N h)))
  r2 : ∀ q n, N.e n₂ q (c n) (state N (g :: h)) =
    (amp n : ℂ) • N.e n₁ (c n) 0 (N.e n₂ q 0 (p' (own n) (state N h)))
  mv : ∀ x, p x (state N (g :: h)) =
    ∑ n, if own n = x then N.e n₁ (c n) (c n) (state N (g :: h)) else 0

theorem exists_refined (h : Hist N) {S S' : Finset ι} {p p' : Fin 3 → H →L[ℂ] H}
    (hp : ProjFam N (Fin 3) S p) (hp' : ProjFam N (Fin 3) S' p') (dS : Disjoint S S')
    (hpp : ∀ x, p x (state N h) = p' x (state N h)) {T : Type} [Fintype T] [DecidableEq T]
    (own : T → Fin 3) (amp : T → ℝ) (hamp : ∀ x, ∑ n, (if own n = x then amp n * amp n else 0) = 1)
    (c : T → ℕ) (hc : Function.Injective c) (c0 : ∀ n, c n ≠ 0) {n₁ n₂ : ι} (n12 : n₁ ≠ n₂)
    (h1 : n₁ ∉ S ∪ S' ∪ sup N h) (h2 : n₂ ∉ S ∪ S' ∪ sup N h) :
    Nonempty (Refined (S := S) (S' := S') h p p' own amp c n₁ n₂) := by
  set Ψ := state N h with hΨ
  simp only [Finset.mem_union, not_or] at h1 h2
  have b1 : N.e n₁ 0 0 Ψ = Ψ := blank_state N h h1.2
  have b2 : N.e n₂ 0 0 Ψ = Ψ := blank_state N h h2.2
  have C12 : ∀ a b a' b', N.e n₁ a b * N.e n₂ a' b' = N.e n₂ a' b' * N.e n₁ a b :=
    fun _ _ _ _ => N.comm (by simpa using n12) (N.e_mem _ _ _) (N.e_mem _ _ _)
  let E : ℕ → ℕ → H →L[ℂ] H := fun a b => N.e n₁ a b * N.e n₂ a b
  have Em : ∀ a b, E a b ∈ N.loc ({n₁, n₂} : Finset ι) := fun a b =>
    mul_mem (N.mono (by simp) (N.e_mem _ _ _)) (N.mono (by simp) (N.e_mem _ _ _))
  have Es : ∀ a b, star (E a b) = E b a := fun a b => by
    simp only [E, star_mul, N.e_star]; exact (C12 _ _ _ _).symm
  have EE : ∀ a b a' b', E a b * E a' b' = if b = a' then E a b' else 0 := fun a b a' b' => by
    have : E a b * E a' b' = N.e n₁ a b * N.e n₁ a' b' * (N.e n₂ a b * N.e n₂ a' b') := by
      simp only [E]
      calc _ = N.e n₁ a b * (N.e n₂ a b * N.e n₁ a' b') * N.e n₂ a' b' := by noncomm_ring
        _ = _ := by rw [← C12]; noncomm_ring
    rw [this, N.e_mul, N.e_mul]; split_ifs <;> simp [E]
  have dn : Disjoint S' ({n₁, n₂} : Finset ι) := by simp [h1.1.2, h2.1.2]
  have pE : ∀ x a b, p' x * E a b = E a b * p' x := fun x a b => N.comm dn (hp'.mem x) (Em a b)
  let R : T → H →L[ℂ] H := fun n => p' (own n) * E (c n) 0
  let t : H →L[ℂ] H := ∑ n, (amp n : ℂ) • R n
  have sR : ∀ n, star (R n) = p' (own n) * E 0 (c n) := fun n => by
    simp only [R, star_mul, Es, hp'.sa]; exact (pE _ _ _).symm
  have cs : ∀ r : ℝ, star (r : ℂ) = r := fun r => Complex.conj_ofReal r
  have st : star t = ∑ n, (amp n : ℂ) • (p' (own n) * E 0 (c n)) := by
    simp only [t, star_sum, star_smul, cs, sR]
  have prod : ∀ x y a b a' b', p' x * E a b * (p' y * E a' b') =
      p' x * p' y * (E a b * E a' b') := fun x y a b a' b' => by
    calc _ = p' x * (E a b * p' y) * E a' b' := by noncomm_ring
      _ = _ := by rw [← pE]; noncomm_ring
  have tt : t * t = 0 := by
    simp only [t, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, R, prod, EE]
    refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg (Ne.symm (c0 _))]; simp
  have stt : star t * t = ∑ n, ((amp n * amp n : ℝ) : ℂ) • (p' (own n) * E 0 0) := by
    rw [st]
    simp only [t, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, R, prod, EE, hc.eq_iff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_eq_single n]
    · rw [if_pos rfl, hp'.mul, if_pos rfl]; push_cast; rfl
    · intro m _ hm
      first
        | (rw [if_neg hm]; simp)
        | (rw [if_neg (Ne.symm hm)]; simp)
    · simp
  have weight : ∀ x, ∑ n, (if own n = x then ((amp n * amp n : ℝ) : ℂ) else 0) = 1 := fun x => by
    have := congrArg (fun r : ℝ => (r : ℂ)) (hamp x)
    simpa only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero,
      Complex.ofReal_one] using this
  have ttt : t * star t * t = t := by
    rw [mul_assoc, stt]
    simp only [t, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, R, prod, EE, if_true, hp'.mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    have : ∀ m, ((amp n : ℂ) * ((amp m * amp m : ℝ) : ℂ)) •
        ((if own n = own m then p' (own n) else 0) * E (c n) 0) =
        (if own m = own n then ((amp m * amp m : ℝ) : ℂ) else 0) •
          ((amp n : ℂ) • (p' (own n) * E (c n) 0)) := fun m => by
      by_cases e : own m = own n
      · rw [if_pos e, if_pos e.symm, smul_smul, mul_comm]
      · rw [if_neg e, if_neg (Ne.symm e)]; simp
    simp only [this, ← Finset.sum_smul, weight, one_smul]
  have tm : t ∈ N.loc (S' ∪ {n₁, n₂}) := sum_mem fun n _ => (N.loc _).smul_mem
    (mul_mem (N.mono Finset.subset_union_left (hp'.mem _))
      (N.mono Finset.subset_union_right (Em _ _))) _
  let g : Gate N := swapGate N (S' ∪ {n₁, n₂}) t tm tt ttt
  have bp1 : ∀ x, N.e n₁ 0 0 (p' x Ψ) = p' x Ψ := fun x => blank_of_local (hp'.mem x) h1.1.2 h1.2
  have bp2 : ∀ x, N.e n₂ 0 0 (p' x Ψ) = p' x Ψ := fun x => blank_of_local (hp'.mem x) h2.1.2 h2.2
  have pp : ∀ x y v, p' x (p' y v) = if x = y then p' x v else 0 := fun x y v => by
    rw [mul_app (hp'.mul x y)]; split_ifs <;> simp
  have kill : ∀ v, N.e n₂ 0 0 v = v → star t v = 0 := fun v hv => by
    rw [st]
    simp only [_root_.sum_apply, _root_.smul_apply,
      mul_apply_eq_comp, E]
    exact Finset.sum_eq_zero fun n _ => by rw [e_kill N hv _ (c0 n)]; simp
  have mvp : ∀ x, g.U (p' x Ψ) =
      ∑ n, if own n = x then (amp n : ℂ) • E (c n) 0 (p' (own n) Ψ) else 0 := fun x => by
    have e1 : t (p' x Ψ) = ∑ n, if own n = x then (amp n : ℂ) • E (c n) 0 (p' (own n) Ψ) else 0 := by
      simp only [t, _root_.sum_apply, _root_.smul_apply, R,
        mul_apply_eq_comp (p' _)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [comm_apply (pE _ _ _), pp]
      split_ifs with e
      · subst e; rfl
      · simp
    have e2 : star t (t (p' x Ψ)) = p' x Ψ := by
      rw [mul_app stt]
      simp only [_root_.sum_apply, _root_.smul_apply,
        mul_apply_eq_comp, E, bp1, bp2, pp]
      have : ∀ n, ((amp n * amp n : ℝ) : ℂ) • (if own n = x then p' (own n) Ψ else 0) =
          (if own n = x then ((amp n * amp n : ℝ) : ℂ) else 0) • p' x Ψ := fun n => by
        split_ifs with e
        · rw [e]
        · simp
      simp only [this, ← Finset.sum_smul, weight, one_smul]
    rw [show g.U = (swapGate N (S' ∪ {n₁, n₂}) t tm tt ttt).U from rfl,
      swapGate_apply_move (kill _ (bp2 x)) e2, e1]
  let o := Ψ - ∑ x, p' x Ψ
  have o1 : N.e n₁ 0 0 o = o := by simp only [o, map_sub, map_sum, b1, bp1]
  have o2 : N.e n₂ 0 0 o = o := by simp only [o, map_sub, map_sum, b2, bp2]
  have po : ∀ x, p' x o = 0 := fun x => by
    simp only [o, map_sub, map_sum, pp, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]
  have fo : g.U o = o := by
    refine swapGate_apply_fix (kill _ o2) ?_
    simp only [t, _root_.sum_apply, _root_.smul_apply, R,
      mul_apply_eq_comp (p' _)]
    exact Finset.sum_eq_zero fun n _ => by rw [comm_apply (pE _ _ _), po]; simp
  have form : state N (g :: h) = ∑ n, (amp n : ℂ) • E (c n) 0 (p' (own n) Ψ) + o := by
    have : Ψ = ∑ x, p' x Ψ + o := by simp only [o]; abel
    calc g.U Ψ = g.U (∑ x, p' x Ψ + o) := by rw [← this]
      _ = _ := by
        rw [map_add, map_sum, fo]; simp only [mvp]
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have R1 : ∀ q n, N.e n₁ q (c n) (state N (g :: h)) =
      (amp n : ℂ) • N.e n₁ q 0 (N.e n₂ (c n) 0 (p' (own n) Ψ)) := fun q n => by
    rw [form, map_add, map_sum, e_kill N o1 _ (c0 n), add_zero, Finset.sum_eq_single n]
    · rw [map_smul]; simp only [E, mul_apply_eq_comp]; rw [e_app, if_pos rfl]
    · intro m _ hm
      rw [map_smul]; simp only [E, mul_apply_eq_comp]
      rw [e_app, if_neg (by rw [hc.eq_iff]; exact Ne.symm hm), smul_zero]
    · simp
  have R2 : ∀ q n, N.e n₂ q (c n) (state N (g :: h)) =
      (amp n : ℂ) • N.e n₁ (c n) 0 (N.e n₂ q 0 (p' (own n) Ψ)) := fun q n => by
    rw [form, map_add, map_sum, e_kill N o2 _ (c0 n), add_zero, Finset.sum_eq_single n]
    · rw [map_smul]; simp only [E, mul_apply_eq_comp]
      rw [← comm_apply (C12 _ _ _ _), e_app, if_pos rfl]
    · intro m _ hm
      rw [map_smul]; simp only [E, mul_apply_eq_comp]
      rw [← comm_apply (C12 _ _ _ _), e_app, if_neg (by rw [hc.eq_iff]; exact Ne.symm hm)]; simp
    · simp
  refine ⟨⟨g, rfl, R1, R2, fun x => ?_⟩⟩
  have d : Disjoint S g.S := by
    change Disjoint S (S' ∪ {n₁, n₂})
    simp only [Finset.disjoint_union_right, Finset.disjoint_insert_right,
      Finset.disjoint_singleton_right]
    exact ⟨dS, h1.1.1, h2.1.1⟩
  have : p x (state N (g :: h)) = g.U (p x Ψ) := comm_apply (N.comm d (hp.mem x) g.mem) Ψ
  rw [this, hpp, mvp]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [R1]; simp only [E, mul_apply_eq_comp]

theorem fam3_isEv {h : Hist N} {S S' : Finset ι} {p p' : Fin 3 → H →L[ℂ] H}
    (hp : ProjFam N (Fin 3) S p) (hp' : ProjFam N (Fin 3) S' p') (dS : Disjoint S S')
    (hpp : ∀ x, p x (state N h) = p' x (state N h)) (x y : Fin 3) (hxy : x ≠ y) :
    ∃ E : Ev N h, E.S = S ∧ E.P = p x + p y := by
  have pr' : ∀ {S : Finset ι} {p : Fin 3 → H →L[ℂ] H}, ProjFam N (Fin 3) S p →
      star (p x + p y) = p x + p y ∧ (p x + p y) * (p x + p y) = p x + p y := fun {S p} hp => by
    refine ⟨by rw [star_add, hp.sa, hp.sa], ?_⟩
    rw [add_mul, mul_add, mul_add, hp.mul, hp.mul, hp.mul, hp.mul, if_pos rfl, if_pos rfl,
      if_neg hxy, if_neg hxy.symm, add_zero, zero_add]
  exact ⟨⟨S, p x + p y, add_mem (hp.mem _) (hp.mem _), (pr' hp).1, (pr' hp).2,
    S', p' x + p' y, dS, add_mem (hp'.mem _) (hp'.mem _), (pr' hp').1, (pr' hp').2, by
      simp only [_root_.add_apply, hpp]⟩, rfl, rfl⟩

theorem exists_m {u v : ℝ} (hu : 0 < u) (huv : u < v) : ∃ m : ℕ,
    ((4 * 2 ^ (2 * m) + 4 * 2 ^ m * 24 : ℕ) : ℝ) * (u / (4 * 2 ^ (2 * m) : ℕ)) < v := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (24 * u / (v - u)) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨m, ?_⟩
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hd : 24 * u < 2 ^ m * (v - u) := (div_lt_iff₀ (sub_pos.2 huv)).1 hm
  have e : ((4 * 2 ^ (2 * m) + 4 * 2 ^ m * 24 : ℕ) : ℝ) * (u / (4 * 2 ^ (2 * m) : ℕ)) =
      u + 24 * u / 2 ^ m := by
    push_cast; rw [two_mul, pow_add]; field_simp
  rw [e]
  have : 24 * u / 2 ^ m < v - u := by rw [div_lt_iff₀ h2]; linarith
  linarith

/-- **FR.** Comparaison dans une même famille copiée. **EN.** Comparison inside one copied family. -/
theorem family_lt (pr : Principles N le) {h : Hist N} {S S' : Finset ι}
    {p p' : Fin 3 → H →L[ℂ] H} (hp : ProjFam N (Fin 3) S p) (hp' : ProjFam N (Fin 3) S' p')
    (dS : Disjoint S S') (hpp : ∀ x, p x (state N h) = p' x (state N h))
    (hlt : ‖p 0 (state N h)‖ < ‖p 1 (state N h)‖) (E F : Ev N h) (ES : E.S = S)
    (EP : E.P = p 0 + p 2) (FS : F.S = S) (FP : F.P = p 1 + p 2) : Lt le E F := by
  set Ψ := state N h with hΨ
  have hv0 : 0 < ‖p 1 Ψ‖ := (norm_nonneg _).trans_lt hlt
  have hb0 : p 1 Ψ ≠ 0 := norm_pos_iff.1 hv0
  by_cases ha : p 0 Ψ = 0
  · -- poids nul
    let Gc : Ev N h := ⟨S, p 2, hp.mem 2, hp.sa 2, by rw [hp.mul, if_pos rfl], S', p' 2, dS,
      hp'.mem 2, hp'.sa 2, by rw [hp'.mul, if_pos rfl], (hpp 2).symm⟩
    let Gc' : Ev N h := ⟨S', p' 2, hp'.mem 2, hp'.sa 2, by rw [hp'.mul, if_pos rfl], S, p 2, dS.symm,
      hp.mem 2, hp.sa 2, by rw [hp.mul, if_pos rfl], hpp 2⟩
    have s1 : Eqv le E Gc' := corr_eqv pr _ _ (by rw [ES]; exact dS) (by
      rw [EP, _root_.add_apply, ← hΨ, ha, zero_add]; exact hpp 2)
    have s2 : Eqv le Gc' Gc := corr_eqv pr _ _ dS.symm (hpp 2).symm
    have s3 : Lt le Gc F := pr.dom _ _ FS.symm (by
      change F.P * p 2 = p 2
      rw [FP, add_mul, hp.mul, hp.mul, if_neg (by decide), if_pos rfl, zero_add]) (by
      change (F.P - p 2) Ψ ≠ 0
      rw [FP, add_sub_cancel_right]; exact hb0)
    exact (s1.trans' pr s2).lt pr s3
  have hu0 : 0 < ‖p 0 Ψ‖ := norm_pos_iff.2 ha
  set u := ‖p 0 Ψ‖ ^ 2 with hu
  set v := ‖p 1 Ψ‖ ^ 2 with hv
  have u0 : 0 < u := by positivity
  have v0 : 0 < v := by positivity
  have uv : u < v := pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
  obtain ⟨m, hm⟩ := exists_m u0 uv
  set M := 4 * 2 ^ (2 * m) with hM
  set M₂ := 4 * 2 ^ (2 * m) + 4 * 2 ^ m * 24 with hM₂
  have M0 : (0 : ℝ) < M := by rw [hM]; positivity
  let K := Fin M ⊕ Fin M₂
  let T := K ⊕ Fin 2
  let g₀ : ℝ := √(u / M)
  have g0pos : 0 < g₀ := Real.sqrt_pos.2 (div_pos u0 M0)
  have g0sq : g₀ * g₀ = u / M := Real.mul_self_sqrt (div_pos u0 M0).le
  let ρ : ℝ := √(v - M₂ * (u / M))
  have ρpos : 0 < ρ := Real.sqrt_pos.2 (sub_pos.2 hm)
  have ρsq : ρ * ρ = v - M₂ * (u / M) := Real.mul_self_sqrt (sub_pos.2 hm).le
  let own : T → Fin 3 := Sum.elim (Sum.elim (fun _ => 0) (fun _ => 1)) ![1, 2]
  let amp : T → ℝ := Sum.elim (Sum.elim (fun _ => g₀ / ‖p 0 Ψ‖) (fun _ => g₀ / ‖p 1 Ψ‖))
    ![ρ / ‖p 1 Ψ‖, 1]
  have hamp : ∀ x, ∑ n, (if own n = x then amp n * amp n else 0) = 1 := by
    intro x
    have q0 : g₀ / ‖p 0 Ψ‖ * (g₀ / ‖p 0 Ψ‖) = 1 / M := by
      rw [div_mul_div_comm, g0sq, ← pow_two, ← hu]; field_simp
    have q1 : g₀ / ‖p 1 Ψ‖ * (g₀ / ‖p 1 Ψ‖) = u / M / v := by
      rw [div_mul_div_comm, g0sq, ← pow_two, ← hv]
    have q2 : ρ / ‖p 1 Ψ‖ * (ρ / ‖p 1 Ψ‖) = (v - M₂ * (u / M)) / v := by
      rw [div_mul_div_comm, ρsq, ← pow_two, ← hv]
    fin_cases x
    · simp [T, K, own, amp, Fintype.sum_sum_type, Fin.sum_univ_two, q0]
      try field_simp
    · simp [T, K, own, amp, Fintype.sum_sum_type, Fin.sum_univ_two, q1, q2]
      field_simp; ring
    · simp [T, K, own, amp, Fintype.sum_sum_type, Fin.sum_univ_two]
  let c : T → ℕ := fun n => (Fintype.equivFin T n : ℕ) + 1
  have hc : Function.Injective c := fun a b e => by
    simpa only [c, add_left_inj, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq] using e
  have c0 : ∀ n, c n ≠ 0 := fun n => Nat.succ_ne_zero _
  obtain ⟨n₁, h1⟩ := exists_fresh (S ∪ S' ∪ sup N h)
  obtain ⟨n₂, h2'⟩ := exists_fresh (insert n₁ (S ∪ S' ∪ sup N h))
  rw [Finset.mem_insert, not_or] at h2'
  obtain ⟨n21, h2⟩ := h2'
  obtain ⟨X⟩ := exists_refined h hp hp' dS hpp own amp hamp c hc c0 (Ne.symm n21) h1 h2
  set Φ := state N (X.g :: h) with hΦ
  let R₀ := S ∪ S' ∪ sup N h
  have h1' := h1; have h2'' := h2
  simp only [Finset.mem_union, not_or] at h1' h2''
  let ω : K → H := Sum.elim (fun _ => ((‖p 0 Ψ‖⁻¹ : ℝ) : ℂ) • p 0 Ψ)
    (fun _ => ((‖p 1 Ψ‖⁻¹ : ℝ) : ℂ) • p 1 Ψ)
  have sec : ∀ k, ∀ i ∉ R₀, N.e i 0 0 (ω k) = ω k := by
    intro k i hi
    simp only [R₀, Finset.mem_union, not_or] at hi
    rcases k with k | k
    · change N.e i 0 0 (_ • p 0 Ψ) = _ • p 0 Ψ
      rw [map_smul, blank_of_local (hp.mem 0) hi.1.1 hi.2]
    · change N.e i 0 0 (_ • p 1 Ψ) = _ • p 1 Ψ
      rw [map_smul, blank_of_local (hp.mem 1) hi.1.1 hi.2]
  have unit : ∀ k, ⟪ω k, ω k⟫_ℂ = 1 := by
    have gen : ∀ w : H, w ≠ 0 → ⟪((‖w‖⁻¹ : ℝ) : ℂ) • w, ((‖w‖⁻¹ : ℝ) : ℂ) • w⟫_ℂ = 1 := fun w hw => by
      have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
      rw [inner_self_eq_norm_sq_to_K, norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ hn]; simp
    rintro (k | k)
    · exact gen _ ha
    · exact gen _ hb0
  have ωne : ∀ k, ω k ≠ 0 := fun k e => by have := unit k; rw [e] at this; simp at this
  have ampω : ∀ k : K, (amp (Sum.inl k) : ℂ) • p' (own (Sum.inl k)) Ψ = (g₀ : ℂ) • ω k := by
    rintro (k | k)
    · change ((g₀ / ‖p 0 Ψ‖ : ℝ) : ℂ) • p' 0 Ψ = (g₀ : ℂ) • ((‖p 0 Ψ‖⁻¹ : ℝ) : ℂ) • p 0 Ψ
      rw [← hpp, smul_smul]; congr 1; push_cast; rw [div_eq_mul_inv]
    · change ((g₀ / ‖p 1 Ψ‖ : ℝ) : ℂ) • p' 1 Ψ = (g₀ : ℂ) • ((‖p 1 Ψ‖⁻¹ : ℝ) : ℂ) • p 1 Ψ
      rw [← hpp, smul_smul]; congr 1; push_cast; rw [div_eq_mul_inv]
  have A1 : ∀ q (k : K), N.e n₁ q (c (Sum.inl k)) Φ =
      (g₀ : ℂ) • N.e n₁ q 0 (N.e n₂ (c (Sum.inl k)) 0 (ω k)) := fun q k => by
    rw [hΦ, X.r1, ← map_smul, ← map_smul, ampω, map_smul, map_smul]
  have A2 : ∀ q (k : K), N.e n₂ q (c (Sum.inl k)) Φ =
      (g₀ : ℂ) • N.e n₁ (c (Sum.inl k)) 0 (N.e n₂ q 0 (ω k)) := fun q k => by
    rw [hΦ, X.r2, ← map_smul, ← map_smul, ampω, map_smul, map_smul]
  have kbc1 : ∀ x y a b, N.kb R₀ x y * N.e n₁ a b = N.e n₁ a b * N.kb R₀ x y := fun x y a b =>
    N.comm (by simpa [R₀] using h1) (N.kb_mem _ _ _) (N.e_mem _ _ _)
  have kbc2 : ∀ x y a b, N.kb R₀ x y * N.e n₂ a b = N.e n₂ a b * N.kb R₀ x y := fun x y a b =>
    N.comm (by simpa [R₀] using h2) (N.kb_mem _ _ _) (N.e_mem _ _ _)
  let ζ : T := Sum.inr 1
  have cK : ∀ k : K, c ζ ≠ c (Sum.inl k) := fun k e => by have := hc e; simp [ζ] at this
  let π : Pres N (X.g :: h) K := {
    S := {n₁}
    S' := R₀ ∪ {n₂}
    A := fun k l => N.e n₁ (c (Sum.inl k)) (c (Sum.inl l))
    B := fun k l => N.kb R₀ (ω k) (ω l) * N.e n₂ (c (Sum.inl k)) (c (Sum.inl l))
    Z := N.e n₁ (c ζ) (c ζ)
    Z' := N.e n₂ (c ζ) (c ζ)
    dis := by
      rw [Finset.disjoint_singleton_left, Finset.mem_union, not_or]
      exact ⟨h1, by simpa using Ne.symm n21⟩
    mA := (siteMU N n₁).comp (fun k : K => c (Sum.inl k)) (hc.comp Sum.inl_injective)
    mB := by
      refine ⟨fun k l => mul_mem (N.mono Finset.subset_union_left (N.kb_mem _ _ _))
        (N.mono Finset.subset_union_right (N.e_mem _ _ _)), fun k l => ?_, fun k l k' l' => ?_⟩
      · rw [star_mul, N.e_star, N.kb_star, kbc2]
      · have : N.kb R₀ (ω k) (ω l) * N.e n₂ (c (Sum.inl k)) (c (Sum.inl l)) *
            (N.kb R₀ (ω k') (ω l') * N.e n₂ (c (Sum.inl k')) (c (Sum.inl l'))) =
            N.kb R₀ (ω k) (ω l) * N.kb R₀ (ω k') (ω l') *
            (N.e n₂ (c (Sum.inl k)) (c (Sum.inl l)) * N.e n₂ (c (Sum.inl k')) (c (Sum.inl l'))) := by
          calc _ = N.kb R₀ (ω k) (ω l) * (N.e n₂ (c (Sum.inl k)) (c (Sum.inl l)) *
                N.kb R₀ (ω k') (ω l')) * N.e n₂ (c (Sum.inl k')) (c (Sum.inl l')) := by noncomm_ring
            _ = _ := by rw [← kbc2]; noncomm_ring
        rw [this, N.e_mul, N.kb_mul _ _ _ _ _ (sec l) (sec k')]
        have iff' : c (Sum.inl l) = c (Sum.inl k') ↔ l = k' :=
          ⟨fun e => Sum.inl.inj (hc e), fun e => by rw [e]⟩
        simp only [iff']
        by_cases e : l = k'
        · subst e; rw [unit, one_smul, if_pos rfl, if_pos rfl]
        · rw [if_neg e, if_neg e, mul_zero]
    AB := fun k l => by
      change N.e n₁ _ _ Φ = (N.kb R₀ (ω l) (ω k) * N.e n₂ _ _) Φ
      rw [mul_apply_eq_comp, A1, A2, map_smul, comm_apply (kbc1 _ _ _ _),
        comm_apply (kbc2 _ _ _ _), N.kb_apply _ _ _ _ (sec l) (sec k) (sec k), unit, one_smul]
    ne := fun k => by
      change N.e n₁ _ _ Φ ≠ 0
      rw [A1]
      refine smul_ne_zero (by exact_mod_cast g0pos.ne') fun e => ωne k ?_
      have := congrArg (fun w => N.e n₂ 0 (c (Sum.inl k)) (N.e n₁ 0 (c (Sum.inl k)) w)) e
      simp only [e_app, if_true, map_zero] at this
      rw [comm_apply (N.comm (S := {n₁}) (T := {n₂}) (by simpa using Ne.symm n21) (N.e_mem _ _ _)
        (N.e_mem _ _ _)), e_app, if_pos rfl, sec k n₁ h1, sec k n₂ h2] at this
      exact this
    Zm := N.e_mem _ _ _
    Zs := N.e_star _ _ _
    Zi := by rw [N.e_mul, if_pos rfl]
    ZA := fun k l => by rw [N.e_mul, if_neg (cK k)]
    Zm' := N.mono Finset.subset_union_right (N.e_mem _ _ _)
    Zs' := N.e_star _ _ _
    Zi' := by rw [N.e_mul, if_pos rfl]
    ZB := fun k l => by
      rw [← mul_assoc, ← kbc2, mul_assoc, N.e_mul, if_neg (cK k), mul_zero]
    ZZ := by
      change N.e n₁ _ _ Φ = N.e n₂ _ _ Φ
      rw [hΦ, X.r1, X.r2] }
  let P : Matrix K K ℂ := fromBlocks 1 0 0 0
  let Q : Matrix K K ℂ := fromBlocks 0 0 0 1
  have z0 : ∀ {n : ℕ}, IsPr (0 : Matrix (Fin n) (Fin n) ℂ) :=
    ⟨conjTranspose_zero, Matrix.mul_zero _⟩
  have hP : IsPr P := isPr_blocks isPr_one z0
  have hQ : IsPr Q := isPr_blocks z0 isPr_one
  have mid : Lt le (π.ev P hP) (π.ev Q hQ) := by
    refine orth_blocks pr m hP hQ ?_ ?_ ?_ _ π hP hQ
    · simp only [P, Q]; rw [fromBlocks_multiply]; simp
    · simp only [P]; rw [trace_fromBlocks, trace_one, trace_zero, Fintype.card_fin, add_zero]
    · simp only [Q]; rw [trace_fromBlocks, trace_one, trace_zero, Fintype.card_fin, zero_add]
  have opP : op π.A P = ∑ i : Fin M, N.e n₁ (c (Sum.inl (Sum.inl i))) (c (Sum.inl (Sum.inl i))) := by
    simp only [P]; rw [op_blocks]
    simp only [op, one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Matrix.zero_apply, Finset.sum_const_zero, add_zero]
    rfl
  have opQ : op π.A Q = ∑ j : Fin M₂, N.e n₁ (c (Sum.inl (Sum.inr j))) (c (Sum.inl (Sum.inr j))) := by
    simp only [Q]; rw [op_blocks]
    simp only [op, one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Matrix.zero_apply, Finset.sum_const_zero, zero_add]
    rfl
  have m0 : p 0 Φ = (op π.A P) Φ := by
    rw [hΦ, X.mv, opP]
    simp [T, K, own, Fintype.sum_sum_type, Fin.sum_univ_two]
  let r : T := Sum.inr 0
  have m1 : p 1 Φ = (op π.A Q) Φ + N.e n₁ (c r) (c r) Φ := by
    rw [hΦ, X.mv, opQ]
    simp [T, K, own, r, Fintype.sum_sum_type, Fin.sum_univ_two]
  have m2 : p 2 Φ = N.e n₁ (c ζ) (c ζ) Φ := by
    rw [hΦ, X.mv]
    simp [T, K, own, ζ, Fintype.sum_sum_type, Fin.sum_univ_two]
  -- événement final sur n₁
  have rK : ∀ k : K, c r ≠ c (Sum.inl k) := fun k e => by have := hc e; simp [r] at this
  have rζ : c r ≠ c ζ := fun e =>
    absurd (Sum.inr.inj (hc e) : (0 : Fin 2) = 1) (by decide)
  have opz : ∀ (M' : Matrix K K ℂ), N.e n₁ (c r) (c r) * op π.A M' = 0 := fun M' => by
    simp only [op, Finset.mul_sum, mul_smul_comm]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    change _ • (N.e n₁ (c r) (c r) * N.e n₁ _ _) = 0
    rw [N.e_mul, if_neg (rK k), smul_zero]
  have rZ : N.e n₁ (c r) (c r) * π.Z = 0 := by
    change N.e n₁ (c r) (c r) * N.e n₁ _ _ = 0; rw [N.e_mul, if_neg rζ]
  set Y := (π.ev Q hQ).P with hY
  have rY : N.e n₁ (c r) (c r) * Y = 0 := by
    change N.e n₁ (c r) (c r) * (op π.A Q + π.Z) = 0; rw [mul_add, opz, rZ, add_zero]
  have Yr : Y * N.e n₁ (c r) (c r) = 0 := by
    have := congrArg star rY
    rwa [star_mul, N.e_star, (π.ev Q hQ).sa, star_zero] at this
  let Fx := F.extend X.g (by
    rw [FS, X.gS]
    simp only [Finset.disjoint_union_left, Finset.disjoint_insert_left,
      Finset.disjoint_singleton_left]
    exact ⟨dS.symm, h1'.1.1, h2''.1.1⟩)
  have FxΦ : F.P Φ = (Y + N.e n₁ (c r) (c r)) Φ := by
    rw [FP, _root_.add_apply, m1, m2]
    change _ = ((op π.A Q + π.Z) + N.e n₁ (c r) (c r)) Φ
    simp only [_root_.add_apply]
    change _ = (op π.A Q) Φ + N.e n₁ (c ζ) (c ζ) Φ + _
    abel
  let G : Ev N (X.g :: h) := {
    S := {n₁}
    P := Y + N.e n₁ (c r) (c r)
    mem := add_mem (π.ev Q hQ).mem (N.e_mem _ _ _)
    sa := by rw [star_add, (π.ev Q hQ).sa, N.e_star]
    idem := by
      rw [add_mul, mul_add, mul_add, (π.ev Q hQ).idem, rY, Yr, N.e_mul, if_pos rfl, add_zero, zero_add]
    copy := ⟨S, F.P, by rw [Finset.disjoint_singleton_left]; exact h1'.1.1, by
      rw [← FS]; exact F.mem, F.sa, F.idem, FxΦ⟩ }
  have dE : Disjoint X.g.S E.S := by
    rw [ES, X.gS]
    simp only [Finset.disjoint_union_left, Finset.disjoint_insert_left,
      Finset.disjoint_singleton_left]
    exact ⟨dS.symm, h1'.1.1, h2''.1.1⟩
  have s1 := extend_eqv pr X.g E dE
  have s2 : Eqv le (E.extend X.g dE) (π.ev P hP) := by
    refine corr_eqv pr _ _ ?_ ?_
    · change Disjoint E.S {n₁}; rw [ES, Finset.disjoint_singleton_right]; exact h1'.1.1
    · change E.P Φ = (op π.A P + π.Z) Φ
      rw [EP, _root_.add_apply, _root_.add_apply, m0, m2]
  have s3 : Lt le (π.ev Q hQ) G := by
    refine pr.dom _ _ rfl ?_ ?_
    · change (Y + N.e n₁ (c r) (c r)) * Y = Y
      rw [add_mul, (π.ev Q hQ).idem, rY, add_zero]
    · change (Y + N.e n₁ (c r) (c r) - Y) Φ ≠ 0
      rw [add_sub_cancel_left, hΦ, X.r1]
      have : amp r ≠ 0 := by simp [amp, r]; exact ⟨ρpos.ne', hb0⟩
      refine smul_ne_zero (by exact_mod_cast this) fun e => hb0 ?_
      have e' := congrArg (fun w => N.e n₂ 0 (c r) (N.e n₁ 0 (c r) w)) e
      simp only [e_app, if_true, map_zero] at e'
      rw [comm_apply (N.comm (S := {n₁}) (T := {n₂}) (by simpa using Ne.symm n21) (N.e_mem _ _ _)
        (N.e_mem _ _ _)), e_app, if_pos rfl, blank_of_local (hp'.mem _) h1'.1.2 h1'.2,
        blank_of_local (hp'.mem _) h2''.1.2 h2''.2, ← hpp] at e'
      simpa [own, r] using e'
  have s4 : Eqv le G Fx := by
    refine corr_eqv pr _ _ ?_ ?_
    · change Disjoint {n₁} F.S; rw [FS, Finset.disjoint_singleton_left]; exact h1'.1.1
    · exact FxΦ.symm
  have s5 := extend_eqv pr X.g F (by
    rw [FS, X.gS]
    simp only [Finset.disjoint_union_left, Finset.disjoint_insert_left,
      Finset.disjoint_singleton_left]
    exact ⟨dS.symm, h1'.1.1, h2''.1.1⟩)
  exact (((s1.trans' pr s2).lt pr (mid.trans' pr s3)).eqv pr s4).eqv pr (s5.symm' pr)

end EverettianProbability.OrdinalBorn
