import EverettianProbability.OrdinalBorn.Cuts

/-!
**FR.** Amorce : une droite et un hyperplan non emboîtés, d'angle de sinus `1/2`,
sont strictement comparés. C'est le seul endroit où un angle non nul est créé.

**EN.** Seed: a line and a hyperplane that are not nested, at an angle of sine
`1/2`, are strictly compared. This is the only place where a nonzero angle is created.
-/

set_option linter.unusedSectionVars false

noncomputable section

open scoped InnerProductSpace Kronecker
open Matrix

namespace EverettianProbability.OrdinalBorn

/-- Index of one three-qubit block. -/
abbrev T8 := Fin 2 × Fin 2 × Fin 2
/-- Index of four copies of a three-qubit block. -/
abbrev L8 := Fin 2 × Fin 2 × (Fin 2 × Fin 4)

def rho : L8 ≃ T8 × Fin 4 where
  toFun p := ((p.1, p.2.1, p.2.2.1), p.2.2.2)
  invFun p := (p.1.1, p.1.2.1, (p.1.2.2, p.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Four copies of an `8 × 8` matrix. -/
def ex (M : Matrix T8 T8 ℂ) : Matrix L8 L8 ℂ := (M ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)).submatrix rho rho

theorem ex_apply (M : Matrix T8 T8 ℂ) (x y w k x' y' w' k') :
    ex M (x, y, (w, k)) (x', y', (w', k')) =
      M (x, y, w) (x', y', w') * (1 : Matrix (Fin 4) (Fin 4) ℂ) k k' := rfl

theorem ex_mul (M M' : Matrix T8 T8 ℂ) : ex M * ex M' = ex (M * M') := by
  simp only [ex]; rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

theorem ex_trace (M : Matrix T8 T8 ℂ) : (ex M).trace = 4 * M.trace := by
  have : (ex M).trace = (M ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)).trace := by
    simp only [ex, trace, diag_apply, submatrix_apply]
    exact rho.sum_comp (fun q => (M ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) q q)
  rw [this, trace_kronecker, trace_one]; simp; ring

theorem ex_smul (c : ℂ) (M : Matrix T8 T8 ℂ) : ex (c • M) = c • ex M := by
  ext ⟨x, y, w, k⟩ ⟨x', y', w', k'⟩
  simp only [ex_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem ex_isPr {M : Matrix T8 T8 ℂ} (h : IsPr M) : IsPr (ex M) := by
  refine ⟨?_, by rw [ex_mul, h.2]⟩
  simp only [ex, conjTranspose_submatrix, conjTranspose_kronecker, h.1, conjTranspose_one]

def vq : T8 → ℚ := fun p => if p = (0, 0, 0) ∨ p = (0, 1, 1) then 1 else 0
def wq : T8 → ℚ := fun p => if p = (0, 0, 0) ∨ p = (1, 0, 1) then 1 else 0
def Pq : Matrix T8 T8 ℚ := fun p q => vq p * vq q / 2
def Rq : Matrix T8 T8 ℚ := fun p q => (if p = q then 1 else 0) - wq p * wq q / 2

/-- Cast of a rational matrix. -/
def cq {m : Type*} (M : Matrix m m ℚ) : Matrix m m ℂ := M.map (fun x => (x : ℂ))

theorem cq_mul {m : Type*} [Fintype m] (M M' : Matrix m m ℚ) : cq M * cq M' = cq (M * M') := by
  ext i j; simp [cq, Matrix.mul_apply]
theorem cq_isPr {m : Type*} [Fintype m] {M : Matrix m m ℚ} (h1 : ∀ i j, M j i = M i j)
    (h2 : M * M = M) : IsPr (cq M) := by
  refine ⟨?_, by rw [cq_mul, h2]⟩
  ext i j; simp [cq, h1 i j]
theorem cq_trace {m : Type*} [Fintype m] (M : Matrix m m ℚ) : (cq M).trace = (M.trace : ℚ) := by
  simp [cq, trace]

theorem Pq_sq : Pq * Pq = Pq := by ext i j; revert i j; decide +kernel
theorem Rq_sq : Rq * Rq = Rq := by ext i j; revert i j; decide +kernel
theorem PRPq : Pq * Rq * Pq = fun i j => (3 / 4) * Pq i j := by ext i j; revert i j; decide +kernel
theorem Pq_tr : Pq.trace = 1 := by decide +kernel
theorem Rq_tr : Rq.trace = 7 := by decide +kernel

theorem Pc_isPr : IsPr (cq Pq) := cq_isPr (by decide +kernel) Pq_sq
theorem Rc_isPr : IsPr (cq Rq) := cq_isPr (by decide +kernel) Rq_sq

/-- The four fourth roots of unity. -/
def zz : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]
def ff (z : Fin 4) : Fin 2 × Fin 2 → ℂ := fun p =>
  ![![1, zz z], ![-star (zz z), zz z * zz z]] p.1 p.2
def gg (z : Fin 4) : Fin 2 → ℂ := ![1, star (zz z)]
def al (z : Fin 4) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun p q => ff z p * star (ff z q) / 4
def la (z : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ := fun p q => gg z p * star (gg z q) / 2

theorem ff_orth (z z' : Fin 4) : ∑ p, star (ff z p) * ff z' p = if z = z' then 4 else 0 := by
  fin_cases z <;> fin_cases z' <;>
    simp [ff, zz, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> norm_num

theorem al_fam : CtrlFam al := by
  refine ⟨fun z => ?_, fun z z' => ?_⟩
  · ext p q; simp [al, conjTranspose_apply]; ring
  · ext p q
    have : (al z * al z') p q = ff z p * star (ff z' q) / 16 * ∑ r, star (ff z r) * ff z' r := by
      simp only [Matrix.mul_apply, al, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [this, ff_orth]
    split_ifs with e
    · subst e; simp only [al]; ring
    · simp

theorem la_isPr (z : Fin 4) : IsPr (la z) := by
  refine ⟨?_, ?_⟩
  · ext p q; simp [la, conjTranspose_apply]; ring
  · ext p q
    have : (la z * la z) p q = gg z p * star (gg z q) / 4 * ∑ r, star (gg z r) * gg z r := by
      simp only [Matrix.mul_apply, la, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    have h : ∑ r, star (gg z r) * gg z r = 2 := by
      fin_cases z <;> simp [gg, zz, Fin.sum_univ_two] <;> norm_num
    rw [this, h]; simp only [la]; ring

def W8 : Matrix T8 T8 ℂ := fun p q => ∑ z, al z (p.1, p.2.1) (q.1, q.2.1) * la z p.2.2 q.2.2
def W8' : Matrix T8 T8 ℂ := fun p q => ∑ z, al z (q.1, q.2.1) (p.1, p.2.1) * la z p.2.2 q.2.2

theorem W8_v (p : T8) : ∑ q, W8 p q * (vq q : ℂ) = vq p := by
  obtain ⟨x, y, w⟩ := p
  fin_cases x <;> fin_cases y <;> fin_cases w <;>
    simp [W8, al, la, ff, gg, zz, vq, Fintype.sum_prod_type, Fin.sum_univ_succ] <;> ring_nf <;>
    simp [Complex.I_sq] <;> norm_num

theorem W8'_w (p : T8) : ∑ q, W8' p q * (wq q : ℂ) = 0 := by
  obtain ⟨x, y, w⟩ := p
  fin_cases x <;> fin_cases y <;> fin_cases w <;>
    simp [W8', al, la, ff, gg, zz, wq, Fintype.sum_prod_type, Fin.sum_univ_succ] <;> ring_nf <;>
    simp [Complex.I_sq] <;> norm_num

theorem W8_P : W8 * cq Pq = cq Pq := by
  ext p q
  have : (W8 * cq Pq) p q = (∑ r, W8 p r * (vq r : ℂ)) * vq q / 2 := by
    simp only [Matrix.mul_apply, cq, map_apply, Pq, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by push_cast; ring
  rw [this, W8_v]; simp [cq, Pq]

theorem W8'_R : W8' * cq Rq = W8' := by
  ext p q
  have : (W8' * cq Rq) p q = W8' p q - (∑ r, W8' p r * (wq r : ℂ)) * wq q / 2 := by
    have e : ∀ r, W8' p r * cq Rq r q =
        (if r = q then W8' p r else 0) - W8' p r * (wq r : ℂ) * wq q / 2 := fun r => by
      simp only [cq, map_apply, Rq]
      split_ifs <;> push_cast <;> ring
    simp only [Matrix.mul_apply, e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.sum_mul, Finset.sum_div]
  rw [this, W8'_w]; simp

theorem W8_tr : W8.trace = 4 := by
  simp [W8, trace, al, la, ff, gg, zz, Fintype.sum_prod_type, Fin.sum_univ_succ] <;> ring_nf <;>
    simp [Complex.I_sq] <;> norm_num
theorem W8'_tr : W8'.trace = 4 := by
  simp [W8', trace, al, la, ff, gg, zz, Fintype.sum_prod_type, Fin.sum_univ_succ] <;> ring_nf <;>
    simp [Complex.I_sq] <;> norm_num

theorem kron_one_isPr {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {M : Matrix m m ℂ}
    (h : IsPr M) : IsPr (M ⊗ₖ (1 : Matrix n n ℂ)) :=
  ⟨by rw [conjTranspose_kronecker, h.1, conjTranspose_one],
   by rw [← mul_kronecker_mul, h.2, Matrix.one_mul]⟩

/-! Controlled forms of the seed projections. -/

def al0 (_ : Unit) : Matrix (Fin 2) (Fin 2) ℂ := cq (fun x x' => if x = 0 ∧ x' = 0 then 1 else 0)
def be : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
  fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 / 2 else 0
def tau : Fin 2 × (Fin 2 × Fin 4) ≃ (Fin 2 × Fin 2) × Fin 4 := (Equiv.prodAssoc _ _ _).symm
def la0 (_ : Unit) : Matrix (Fin 2 × (Fin 2 × Fin 4)) (Fin 2 × (Fin 2 × Fin 4)) ℂ :=
  (cq be ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)).submatrix tau tau

theorem isPr_submatrix {m n : Type*} [Fintype m] [Fintype n] {M : Matrix m m ℂ} (h : IsPr M)
    (e : n ≃ m) : IsPr (M.submatrix e e) :=
  ⟨by rw [conjTranspose_submatrix, h.1], by rw [submatrix_mul_equiv, h.2]⟩

theorem al0_fam : CtrlFam al0 := by
  have h : IsPr (al0 ()) := cq_isPr (by decide +kernel) (by ext i j; revert i j; decide +kernel)
  exact ⟨fun _ => h.1, fun _ _ => by rw [if_pos rfl]; exact h.2⟩
theorem la0_isPr (i : Unit) : IsPr (la0 i) :=
  isPr_submatrix (kron_one_isPr (cq_isPr (by decide +kernel)
    (by ext i j; revert i j; decide +kernel))) _

theorem P_ctl : ex (cq Pq) = ctl (Equiv.refl _) al0 la0 := by
  have key : ∀ x y w x' y' w', Pq (x, y, w) (x', y', w') =
      (if x = 0 ∧ x' = 0 then 1 else 0) * be (y, w) (y', w') := by decide +kernel
  ext ⟨x, y, w, k⟩ ⟨x', y', w', k'⟩
  rw [ex_apply, ctl_apply]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  change ((Pq (x, y, w) (x', y', w') : ℚ) : ℂ) * _ =
    (((if x = 0 ∧ x' = 0 then 1 else 0 : ℚ)) : ℂ) * (((be (y, w) (y', w') : ℚ) : ℂ) * _)
  rw [key, Rat.cast_mul, mul_assoc]; rfl

theorem P_ctl' : ex (cq Pq) = ctl (Equiv.refl _) (fun i => (al0 i)ᵀ) la0 := by
  have : (fun i => (al0 i)ᵀ) = al0 := by
    funext i; ext x x'; simp only [al0, transpose_apply, cq, map_apply]
    congr 1; simp only [and_comm]
  rw [this, P_ctl]

def alq (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℚ := fun y y' => if y = i ∧ y' = i then 1 else 0
theorem alq_mul : ∀ i j : Fin 2, alq i * alq j = if i = j then alq i else 0 := by
  intro i j; ext a b; revert i j a b; decide +kernel
def alR (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := cq (alq i)
def beR (i : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ := fun p q =>
  (if p = q then 1 else 0) - if i = 0 ∧ p.1 = p.2 ∧ q.1 = q.2 then 1 / 2 else 0
def laR (i : Fin 2) : Matrix (Fin 2 × (Fin 2 × Fin 4)) (Fin 2 × (Fin 2 × Fin 4)) ℂ :=
  (cq (beR i) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)).submatrix tau tau

theorem alR_fam : CtrlFam alR := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · ext y y'
    simp only [alR, conjTranspose_apply, cq, map_apply, alq, and_comm]
    split_ifs <;> simp
  · simp only [alR]
    rw [cq_mul, alq_mul]; split_ifs
    · rfl
    · ext a b; simp [cq]
theorem laR_isPr (i : Fin 2) : IsPr (laR i) := by
  refine isPr_submatrix (kron_one_isPr (cq_isPr ?_ ?_)) _
  · revert i; decide +kernel
  · ext a b; revert a b; revert i; decide +kernel

theorem R_ctl : ex (cq Rq) = ctl (Frame.e2 _ _ _) alR laR := by
  have key : ∀ x y w x' y' w', Rq (x, y, w) (x', y', w') =
      ∑ i, (if y = i ∧ y' = i then 1 else 0) * beR i (x, w) (x', w') := by decide +kernel
  ext ⟨x, y, w, k⟩ ⟨x', y', w', k'⟩
  rw [ex_apply, ctl_apply]
  change ((Rq (x, y, w) (x', y', w') : ℚ) : ℂ) * _ =
    ∑ i, (((if y = i ∧ y' = i then 1 else 0 : ℚ)) : ℂ) * (((beR i (x, w) (x', w') : ℚ) : ℂ) * _)
  rw [key, Rat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Rat.cast_mul, mul_assoc]; rfl

theorem R_ctl' : ex (cq Rq) = ctl (Frame.e2 _ _ _) (fun i => (alR i)ᵀ) laR := by
  have : (fun i => (alR i)ᵀ) = alR := by
    funext i; ext x x'; simp only [alR, transpose_apply, cq, map_apply, alq]
    congr 1; simp only [and_comm]
  rw [this, R_ctl]

def laW (z : Fin 4) : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := la z ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)

theorem W_ctl : ex W8 = ctl (Frame.e12 _ _ _) al laW := by
  ext ⟨x, y, w, k⟩ ⟨x', y', w', k'⟩
  rw [ex_apply, ctl_apply]
  simp only [W8, Finset.sum_mul, laW, kroneckerMap_apply, mul_assoc]
  rfl
theorem W_ctl' : ex W8' = ctl (Frame.e12 _ _ _) (fun z => (al z)ᵀ) laW := by
  ext ⟨x, y, w, k⟩ ⟨x', y', w', k'⟩
  rw [ex_apply, ctl_apply]
  simp only [W8', Finset.sum_mul, laW, kroneckerMap_apply, mul_assoc]
  rfl

theorem EW_isPr : IsPr (ex W8) := by
  rw [W_ctl]; exact ctl_isPr _ al_fam fun z => kron_one_isPr (la_isPr z)
theorem EW_isPr' : IsPr (ex W8') := by
  rw [W_ctl']; exact ctl_isPr _ al_fam.tr fun z => kron_one_isPr (la_isPr z)

variable {ι H : Type*} [DecidableEq ι] [Infinite ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N : RegisterNet ι H} {le : Rel N}

theorem ev_congr {K : Type*} [Fintype K] [DecidableEq K] {h : Hist N} (π : Pres N h K)
    {P Q : Matrix K K ℂ} (e : P = Q) (hP : IsPr P) (hQ : IsPr Q) : π.ev P hP = π.ev Q hQ := by
  subst e; rfl

theorem blocks_dom {K J : Type*} [Fintype K] [Fintype J] {P Q : Matrix K K ℂ} {C : Matrix J J ℂ}
    (hC : IsPr C) (h : Q * P = P) :
    fromBlocks Q 0 0 C * fromBlocks P 0 0 C = fromBlocks P 0 0 C := by
  rw [fromBlocks_multiply, h, hC.2]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem seed_UL (pr : Principles N le) {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ} (hC : IsPr C) :
    UL le (fromBlocks (ex (cq Pq)) 0 0 C) (fromBlocks (ex (cq Rq)) 0 0 C) := by
  intro h π hP hR
  obtain ⟨h', F, hF⟩ := exists_frame pr π (Sum.inl (0, 0, (0, 0)))
  have s1 : Eqv le ((F.pres true true true).ev _ hP) ((F.pres false true true).ev _ hP) := by
    have := F.switch1 pr hC true true true al0_fam la0_isPr
    rwa [ev_congr _ (congrArg (fun M => fromBlocks M 0 0 C) P_ctl.symm) _ hP,
      ev_congr _ (congrArg (fun M => fromBlocks M 0 0 C) P_ctl'.symm) _ hP] at this
  have s2 : Lt le ((F.pres false true true).ev _ hP)
      ((F.pres false true true).ev _ (isPr_blocks EW_isPr hC)) := by
    refine Pres.dom _ pr _ _ (blocks_dom hC (by rw [ex_mul, W8_P])) fun e => ?_
    have := congrArg trace (fromBlocks_inj.1 e).1
    rw [ex_trace, ex_trace, W8_tr, cq_trace, Pq_tr] at this
    norm_num at this
  have s3 : Eqv le ((F.pres false true true).ev _ (isPr_blocks EW_isPr hC))
      ((F.pres true false true).ev _ (isPr_blocks EW_isPr' hC)) := by
    have hW : ∀ z, IsPr (laW z) := fun z => kron_one_isPr (la_isPr z)
    have := F.switch12 pr hC false true true al_fam hW
    rwa [ev_congr _ (congrArg (fun M => fromBlocks M 0 0 C) W_ctl.symm) _ (isPr_blocks EW_isPr hC),
      ev_congr _ (congrArg (fun M => fromBlocks M 0 0 C) W_ctl'.symm) _
        (isPr_blocks EW_isPr' hC)] at this
  have s4 : Lt le ((F.pres true false true).ev _ (isPr_blocks EW_isPr' hC))
      ((F.pres true false true).ev _ hR) := by
    refine Pres.dom _ pr _ _ (blocks_dom hC ?_) fun e => ?_
    · have := congrArg conjTranspose (show ex W8' * ex (cq Rq) = ex W8' by rw [ex_mul, W8'_R])
      rwa [conjTranspose_mul, EW_isPr'.1, (ex_isPr Rc_isPr).1] at this
    · have := congrArg trace (fromBlocks_inj.1 e).1
      rw [ex_trace, ex_trace, W8'_tr, cq_trace, Rq_tr] at this
      norm_num at this
  have s5 : Eqv le ((F.pres true false true).ev _ hR) ((F.pres true true true).ev _ hR) := by
    have := F.switch2 pr hC true false true alR_fam laR_isPr
    rwa [ev_congr _ (congrArg (fun M => fromBlocks M 0 0 C) R_ctl.symm) _ hR,
      ev_congr _ (congrArg (fun M => fromBlocks M 0 0 C) R_ctl'.symm) _ hR] at this
  exact ((hF _ hP).lt pr ((s1.lt pr (s2.trans' pr (s3.lt pr s4))).eqv pr s5)).eqv pr
    ((hF _ hR).symm' pr)

/-- **FR.** Amorce. **EN.** Seed. -/
theorem claim_seed (pr : Principles N le) : Claim le (3 / 4) 4 := by
  intro K _ _ P R C hP hR hC CP CR hc tP tR
  refine UL_transfer hP hR hC CP CR (ex_isPr Pc_isPr) (ex_isPr Rc_isPr) (c := 3 / 4) (by norm_num)
    (by norm_num) hc ?_ (r := 4) (g₀ := 24) (g₁ := 0) (by simpa using tP) (by simpa using tR) ?_ ?_
    (by simp) ?_
  · rw [ex_mul, ex_mul, cq_mul, cq_mul, PRPq, ← ex_smul]; congr 1
    ext i j; simp [cq]
  · rw [ex_trace, cq_trace, Pq_tr]; norm_num
  · rw [ex_trace, cq_trace, Rq_tr]; norm_num
  · intro n C₁ C₂ h1 h2 h12 ht
    have : C₂ - C₁ = 0 := eq_zero_of_trace (h1.sub h2 h12) (by simpa using ht)
    rw [sub_eq_zero.1 this]
    exact seed_UL pr h1

end EverettianProbability.OrdinalBorn
