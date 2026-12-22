import EverettianProbability.OrdinalBorn.Seed

/-!
**FR.** Doublement : deux fois plus de plans, un sinus divisé par `√2`, sans
aucun axe supplémentaire. La permutation cyclique `V` d'ordre quatre et la
permutation signée `U` vérifient `(Uᴴ V)² = 1` et `(Uᴴ V⁻¹)² = -1`.

**EN.** Doubling: twice as many planes, a sine divided by `√2`, and no extra
axis. The cyclic permutation `V` of order four and the signed permutation `U`
satisfy `(Uᴴ V)² = 1` and `(Uᴴ V⁻¹)² = -1`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open scoped InnerProductSpace Kronecker
open Matrix

namespace EverettianProbability.OrdinalBorn

theorem trace_fromBlocks {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m m ℂ) (D : Matrix n n ℂ) :
    (fromBlocks A 0 0 D).trace = A.trace + D.trace := by
  simp [trace, Fintype.sum_sum_type]

/-- Cyclic index and sign. -/
abbrev G8 := Fin 4 × Fin 2

def phi : Fin 4 → ℚ := ![1, 1, -1, -1]
/-- Blocks of `U`. -/
def u2 (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℚ := !![0, phi (i - 1); phi i, 0]
def Uq : Matrix G8 G8 ℚ := fun p q => if p.1 = q.1 then u2 p.1 p.2 q.2 else 0
def Vq : Matrix G8 G8 ℚ := fun p q =>
  if p.2 = q.2 ∧ p.1 = (if q.2 = 0 then q.1 + 1 else q.1 - 1) then 1 else 0

theorem Uq_u : Uqᵀ * Uq = 1 := by ext i j; revert i j; decide +kernel
theorem Uq_u' : Uq * Uqᵀ = 1 := by ext i j; revert i j; decide +kernel
theorem Vq_u : Vqᵀ * Vq = 1 := by ext i j; revert i j; decide +kernel
theorem Vq_u' : Vq * Vqᵀ = 1 := by ext i j; revert i j; decide +kernel
/-- **FR.** Premier produit : une involution. **EN.** First product: an involution. -/
theorem gadget_involution : (Uqᵀ * Vq) * (Uqᵀ * Vq) = 1 := by ext i j; revert i j; decide +kernel
/-- **FR.** Second produit : carré `-1`. **EN.** Second product: square `-1`. -/
theorem gadget_antiinvolution : (Uqᵀ * Vqᵀ) * (Uqᵀ * Vqᵀ) = -1 := by
  ext i j; revert i j; decide +kernel
theorem gadget_sym : (Uqᵀ * Vq)ᵀ = Uqᵀ * Vq := by ext i j; revert i j; decide +kernel
theorem gadget_antisym : (Uqᵀ * Vqᵀ)ᵀ = -(Uqᵀ * Vqᵀ) := by ext i j; revert i j; decide +kernel
theorem gadget_trace : (Uqᵀ * Vq).trace = 0 := by decide +kernel

variable (q : ℕ)

/-- Inner index: cyclic index, sign, copy. -/
abbrev B (q : ℕ) := Fin 4 × (Fin 2 × Fin q)
/-- Outer index: cyclic index, trivial factor, graph bit, sign, copy. -/
abbrev Lq (q : ℕ) := Fin 4 × Unit × (Fin 2 × (Fin 2 × Fin q))

def sg : B q ≃ G8 × Fin q := (Equiv.prodAssoc _ _ _).symm

/-- `q` copies of a rational `8 × 8` matrix. -/
def cp (Z : Matrix G8 G8 ℚ) : Matrix (B q) (B q) ℂ :=
  (cq Z ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)).submatrix (sg q) (sg q)

theorem cp_mul (Z Z' : Matrix G8 G8 ℚ) : cp q Z * cp q Z' = cp q (Z * Z') := by
  simp only [cp]; rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul, cq_mul]
theorem cp_H (Z : Matrix G8 G8 ℚ) : (cp q Z)ᴴ = cp q Zᵀ := by
  simp only [cp, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]
  congr 2; ext i j; simp [cq]
theorem cp_one : cp q 1 = 1 := by
  have : cq (1 : Matrix G8 G8 ℚ) = 1 := by ext i j; simp [cq, one_apply, apply_ite]
  simp only [cp, this, one_kronecker_one, submatrix_one_equiv]
theorem cp_neg (Z : Matrix G8 G8 ℚ) : cp q (-Z) = -cp q Z := by
  ext i j; simp [cp, cq]
theorem cp_trace (Z : Matrix G8 G8 ℚ) : (cp q Z).trace = q * (Z.trace : ℚ) := by
  have : (cp q Z).trace = (cq Z ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)).trace := by
    simp only [cp, trace, diag_apply, submatrix_apply]
    exact (sg q).sum_comp (fun r => (cq Z ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) r r)
  rw [this, trace_kronecker, trace_one, cq_trace, Fintype.card_fin]; ring

theorem row_sum {m n : Type*} [Fintype n] (X Y : Matrix m n ℂ) (r t : ℝ) (a a' : m) :
    ∑ x, ((r : ℂ) * X a x) * star ((t : ℂ) * Y a' x) = (r * t : ℂ) * (X * Yᴴ) a a' := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum, star_mul', RCLike.star_def,
    Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem col_sum {m n : Type*} [Fintype m] (X Y : Matrix m n ℂ) (r t : ℝ) (a b : n) :
    ∑ x, star ((r : ℂ) * X x a) * ((t : ℂ) * Y x b) = (r * t : ℂ) * (Xᴴ * Y) a b := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum, star_mul', RCLike.star_def,
    Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Graph isometry `b ↦ (c b, s Z b)`. -/
def gr (c s : ℝ) (Z : Matrix (B q) (B q) ℂ) : Matrix (Lq q) (B q) ℂ := fun l b =>
  if l.2.2.1 = 0 then (c : ℂ) * (1 : Matrix (B q) (B q) ℂ) (l.1, l.2.2.2) b
  else (s : ℂ) * Z (l.1, l.2.2.2) b

theorem sum_Lq (f : Lq q → ℂ) :
    ∑ l, f l = ∑ m : B q, f (m.1, (), (0, m.2)) + ∑ m : B q, f (m.1, (), (1, m.2)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem gr_mul (c s : ℝ) (Y Z : Matrix (B q) (B q) ℂ) :
    (gr q c s Y)ᴴ * gr q c s Z = ((c * c : ℝ) : ℂ) • 1 + ((s * s : ℝ) : ℂ) • (Yᴴ * Z) := by
  ext a b
  rw [Matrix.mul_apply, sum_Lq]
  simp only [conjTranspose_apply, gr, if_true, one_ne_zero, if_false]
  have h1 := col_sum (1 : Matrix (B q) (B q) ℂ) 1 c c a b
  have h2 := col_sum Y Z s s a b
  rw [conjTranspose_one, Matrix.one_mul] at h1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [← h1, ← h2]

/-- Graph projection. -/
def GP (c s : ℝ) (Z : Matrix (B q) (B q) ℂ) : Matrix (Lq q) (Lq q) ℂ := gr q c s Z * (gr q c s Z)ᴴ

theorem gr_iso {c s : ℝ} (hcs : c * c + s * s = 1) {Z : Matrix (B q) (B q) ℂ} (hZ : Zᴴ * Z = 1) :
    (gr q c s Z)ᴴ * gr q c s Z = 1 := by
  rw [gr_mul, hZ, ← add_smul, ← Complex.ofReal_add, hcs, Complex.ofReal_one, one_smul]

theorem isPr_iso {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {v : Matrix m n ℂ}
    {E : Matrix n n ℂ} (h : vᴴ * v = 1) (hE : IsPr E) : IsPr (v * E * vᴴ) := by
  refine ⟨by simp only [conjTranspose_mul, conjTranspose_conjTranspose, hE.1, Matrix.mul_assoc], ?_⟩
  calc v * E * vᴴ * (v * E * vᴴ) = v * (E * (vᴴ * v) * E) * vᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one, hE.2]

theorem trace_iso {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {v : Matrix m n ℂ}
    (E : Matrix n n ℂ) (h : vᴴ * v = 1) : (v * E * vᴴ).trace = E.trace := by
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, h, Matrix.mul_one]

theorem isPr_one {n : Type*} [Fintype n] [DecidableEq n] : IsPr (1 : Matrix n n ℂ) :=
  ⟨conjTranspose_one, Matrix.one_mul _⟩

/-! Controlled forms of the graph projections. -/

/-- Target block of a graph with multiplier `d` on the signs. -/
def gl (c s : ℝ) (d : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p r => if p.1 = 0 then (if r.1 = 0 then (c * c : ℂ) * (1 : Matrix _ _ ℂ) p.2 r.2
      else (c * s : ℂ) * dᴴ p.2 r.2)
    else (if r.1 = 0 then (c * s : ℂ) * d p.2 r.2 else (s * s : ℂ) * (1 : Matrix _ _ ℂ) p.2 r.2)

theorem gl_isPr {c s : ℝ} (hcs : c * c + s * s = 1) {d : Matrix (Fin 2) (Fin 2) ℂ}
    (h1 : dᴴ * d = 1) (h2 : d * dᴴ = 1) : IsPr (gl c s d) := by
  have hc' : (c : ℂ) * c + s * s = 1 := by exact_mod_cast hcs
  let v : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := fun p b =>
    if p.1 = 0 then (c : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) p.2 b else (s : ℂ) * d p.2 b
  have hv : vᴴ * v = 1 := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [conjTranspose_apply, v, if_true, one_ne_zero, if_false]
    rw [col_sum, col_sum, h1, conjTranspose_one, Matrix.one_mul, ← add_mul, hc', one_mul]
  have : gl c s d = v * vᴴ := by
    ext ⟨b, a⟩ ⟨b', a'⟩
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, v, gl]
    by_cases hb : b = 0 <;> by_cases hb' : b' = 0 <;> simp only [hb, hb', if_true, if_false]
    · rw [row_sum, conjTranspose_one, Matrix.one_mul]
    · rw [row_sum, Matrix.one_mul]; rfl
    · rw [row_sum, conjTranspose_one, Matrix.mul_one]; ring
    · rw [row_sum, h2]
  rw [this]
  have := isPr_iso hv isPr_one
  rwa [Matrix.mul_one] at this

def bta : (Fin 2 × (Fin 2 × Fin q)) ≃ (Fin 2 × Fin 2) × Fin q := (Equiv.prodAssoc _ _ _).symm
def pu : Unit × (Fin 2 × (Fin 2 × Fin q)) ≃ (Fin 2 × Fin 2) × Fin q :=
  (Equiv.punitProd _).trans (bta q)

/-- Lift of a target block. -/
def tl (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Unit × (Fin 2 × (Fin 2 × Fin q))) (Unit × (Fin 2 × (Fin 2 × Fin q))) ℂ :=
  (M ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)).submatrix (pu q) (pu q)

theorem tl_isPr {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (h : IsPr M) : IsPr (tl q M) :=
  isPr_submatrix (kron_one_isPr h) _

/-- Entries of a graph projection. -/
theorem GP_apply (c s : ℝ) {Z : Matrix (B q) (B q) ℂ} (hZ : Z * Zᴴ = 1) (i t b x i' t' b' x') :
    GP q c s Z (i, t, (b, x)) (i', t', (b', x')) =
      if b = 0 then (if b' = 0 then (c * c : ℂ) * (1 : Matrix (B q) (B q) ℂ) (i, x) (i', x')
        else (c * s : ℂ) * Zᴴ (i, x) (i', x'))
      else (if b' = 0 then (c * s : ℂ) * Z (i, x) (i', x')
        else (s * s : ℂ) * (1 : Matrix (B q) (B q) ℂ) (i, x) (i', x')) := by
  simp only [GP]
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply (gr q c s Z), gr]
  by_cases hb : b = 0 <;> by_cases hb' : b' = 0 <;> simp only [hb, hb', if_true, if_false]
  · rw [row_sum, conjTranspose_one, Matrix.one_mul]
  · rw [row_sum, Matrix.one_mul]
  · rw [row_sum, conjTranspose_one, Matrix.mul_one]; ring
  · rw [row_sum, hZ]

theorem cp_apply (Z : Matrix G8 G8 ℚ) (i a k i' a' k') :
    cp q Z (i, (a, k)) (i', (a', k')) = (Z (i, a) (i', a') : ℂ) * (1 : Matrix (Fin q) (Fin q) ℂ) k k' :=
  rfl

theorem tl_apply (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (t b a k t' b' a' k') :
    tl q M (t, (b, (a, k))) (t', (b', (a', k'))) =
      M (b, a) (b', a') * (1 : Matrix (Fin q) (Fin q) ℂ) k k' := rfl

/-- **FR.** Si `Z` se décompose par le contrôle, son graphe aussi.
**EN.** If `Z` decomposes along the control, so does its graph. -/
theorem GP_ctl (c s : ℝ) {Z : Matrix G8 G8 ℚ} (hZ : Z * Zᵀ = 1) {α : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    {d : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} (h0 : ∑ i, α i = 1)
    (h1 : ∀ i a i' a', (Z (i, a) (i', a') : ℂ) = ∑ m, α m i i' * d m a a')
    (h2 : ∀ i a i' a', (Z (i', a') (i, a) : ℂ) = ∑ m, α m i i' * (d m)ᴴ a a') :
    GP q c s (cp q Z) = ctl (Equiv.refl _) α (fun m => tl q (gl c s (d m))) := by
  have hZ' : cp q Z * (cp q Z)ᴴ = 1 := by rw [cp_H, cp_mul, hZ, cp_one]
  have one' : ∀ i i', (1 : Matrix (Fin 4) (Fin 4) ℂ) i i' = ∑ m, α m i i' := fun i i' => by
    rw [← h0, Matrix.sum_apply]
  have o2 : ∀ i a k i' a' k', (1 : Matrix (B q) (B q) ℂ) (i, (a, k)) (i', (a', k')) =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) i i' * ((1 : Matrix (Fin 2) (Fin 2) ℂ) a a' *
        (1 : Matrix (Fin q) (Fin q) ℂ) k k') := fun i a k i' a' k' => by
    simp only [one_apply, Prod.mk.injEq]; split_ifs <;> simp_all
  ext ⟨i, t, b, a, k⟩ ⟨i', t', b', a', k'⟩
  rw [GP_apply q c s hZ', ctl_apply]
  simp only [Equiv.refl_apply, tl_apply, gl, cp_H, cp_apply, transpose_apply, o2, one']
  by_cases hb : b = 0 <;> by_cases hb' : b' = 0 <;>
    simp only [hb, hb', if_true, if_false]
  · simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  · rw [h2 i a i' a', Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  · rw [h1 i a i' a', Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  · simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring

/-- Control of `U`: the ordinary basis. -/
def aU (m : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := fun i i' => if i = m ∧ i' = m then 1 else 0
/-- Control of `V`: the Fourier basis. -/
def aV (m : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := fun i i' =>
  zz m ^ (i : ℕ) * star (zz m) ^ (i' : ℕ) / 4
def dV (m : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ := !![star (zz m), 0; 0, zz m]

theorem aU_fam : CtrlFam aU := by
  refine ⟨fun m => ?_, fun m m' => ?_⟩
  · ext i i'; simp only [conjTranspose_apply, aU, and_comm]; split_ifs <;> simp
  · ext i i'
    simp only [Matrix.mul_apply, aU]
    by_cases e : m = m'
    · subst e; rw [if_pos rfl, Finset.sum_eq_single m]
      · by_cases h1 : i = m <;> by_cases h2 : i' = m <;> simp [h1, h2, aU]
      · intro b _ hb; simp [hb]
      · simp
    · rw [if_neg e]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases h1 : b = m
      · subst h1; simp [e]
      · simp [h1]
theorem aU_sum : ∑ i, aU i = 1 := by
  ext i i'; simp only [Matrix.sum_apply, aU, one_apply]
  by_cases e : i = i'
  · subst e; simp
  · rw [if_neg e]; exact Finset.sum_eq_zero fun m _ => by
      rw [if_neg]; rintro ⟨rfl, rfl⟩; exact e rfl
theorem aU_tr : (fun i => (aU i)ᵀ) = aU := by
  funext i; ext a b; simp only [transpose_apply, aU, and_comm]

theorem zz_norm (m : Fin 4) : star (zz m) * zz m = 1 := by
  fin_cases m <;> simp [zz]

theorem zz_orth (m m' : Fin 4) :
    ∑ i : Fin 4, star (zz m) ^ (i : ℕ) * zz m' ^ (i : ℕ) = if m = m' then 4 else 0 := by
  fin_cases m <;> fin_cases m' <;> apply Complex.ext <;>
    simp [zz, Fin.sum_univ_four, pow_succ] <;> norm_num

theorem aV_fam : CtrlFam aV := by
  refine ⟨fun m => ?_, fun m m' => ?_⟩
  · ext i i'; simp only [conjTranspose_apply, aV, star_div₀, star_mul', star_pow, star_star]
    rw [show star (4 : ℂ) = 4 by simp]; ring
  · ext i i'
    have : (aV m * aV m') i i' = zz m ^ (i : ℕ) * star (zz m') ^ (i' : ℕ) / 16 *
        ∑ r : Fin 4, star (zz m) ^ (r : ℕ) * zz m' ^ (r : ℕ) := by
      simp only [Matrix.mul_apply, aV, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [this, zz_orth]
    split_ifs with e
    · subst e; simp only [aV]; ring
    · simp
theorem aV_sum : ∑ i, aV i = 1 := by
  ext i i'
  fin_cases i <;> fin_cases i' <;> apply Complex.ext <;>
    simp [Matrix.sum_apply, aV, zz, Fin.sum_univ_four, one_apply, pow_succ] <;> norm_num

theorem dV_u (m : Fin 4) : (dV m)ᴴ * dV m = 1 ∧ dV m * (dV m)ᴴ = 1 := by
  have h := zz_norm m
  have h' : zz m * star (zz m) = 1 := by rw [mul_comm]; exact h
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [dV, Matrix.mul_apply, Fin.sum_univ_two] <;> first | exact h | exact h'

theorem V_dec : ∀ i a i' a', (Vq (i, a) (i', a') : ℂ) = ∑ m, aV m i i' * dV m a a' := by
  intro i a i' a'
  fin_cases a <;> fin_cases a' <;> fin_cases i <;> fin_cases i' <;> apply Complex.ext <;>
    simp [Vq, aV, dV, zz, Fin.sum_univ_four, pow_succ, (by decide : (-1 : Fin 4) = 3)] <;> norm_num

theorem Vt_dec : ∀ i a i' a', (Vq (i', a') (i, a) : ℂ) = ∑ m, aV m i i' * (dV m)ᴴ a a' := by
  intro i a i' a'
  have hs : ∀ m, aV m i i' = star (aV m i' i) := fun m => by
    have := congrFun (congrFun (aV_fam.sa m) i) i'
    simpa [conjTranspose_apply] using this.symm
  have := congrArg star (V_dec i' a' i a)
  simp only [star_sum, star_mul'] at this
  rw [show ((Vq (i', a') (i, a) : ℚ) : ℂ) = star ((Vq (i', a') (i, a) : ℚ) : ℂ) by simp, this]
  exact Finset.sum_congr rfl fun m _ => by rw [hs m]; rfl

theorem U_dec : ∀ i a i' a', (Uq (i, a) (i', a') : ℂ) = ∑ m, aU m i i' * (cq (u2 m)) a a' := by
  intro i a i' a'
  simp only [Uq, aU, cq, map_apply]
  by_cases e : i = i'
  · subst e; rw [if_pos rfl, Finset.sum_eq_single i]
    · simp
    · intro m _ hm; simp [Ne.symm hm]
    · simp
  · rw [if_neg e, Rat.cast_zero]
    exact (Finset.sum_eq_zero fun m _ => by
      rw [if_neg, zero_mul]; rintro ⟨rfl, rfl⟩; exact e rfl).symm
theorem Ut_dec : ∀ i a i' a', (Uq (i', a') (i, a) : ℂ) = ∑ m, aU m i i' * (cq (u2 m))ᴴ a a' := by
  intro i a i' a'
  rw [U_dec]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [aU, cq, map_apply, conjTranspose_apply, and_comm]; simp
theorem u2_u (m : Fin 4) : (cq (u2 m))ᴴ * cq (u2 m) = 1 ∧ cq (u2 m) * (cq (u2 m))ᴴ = 1 := by
  have h1 : ∀ m, (u2 m)ᵀ * u2 m = 1 := by intro m; ext a b; revert m a b; decide +kernel
  have h2 : ∀ m, u2 m * (u2 m)ᵀ = 1 := by intro m; ext a b; revert m a b; decide +kernel
  have hH : (cq (u2 m))ᴴ = cq (u2 m)ᵀ := by ext i j; simp [cq]
  have o : cq (1 : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by ext i j; simp [cq, one_apply, apply_ite]
  rw [hH, cq_mul, cq_mul, h1, h2, o]; exact ⟨rfl, rfl⟩

theorem GU_ctl (c s : ℝ) : GP q c s (cp q Uq) =
    ctl (Equiv.refl _) aU (fun m => tl q (gl c s (cq (u2 m)))) :=
  GP_ctl q c s Uq_u' aU_sum U_dec Ut_dec
theorem GV_ctl (c s : ℝ) : GP q c s (cp q Vq) =
    ctl (Equiv.refl _) (fun m => (aV m)ᵀᵀ) (fun m => tl q (gl c s (dV m))) :=
  GP_ctl q c s Vq_u' (by simpa using aV_sum) V_dec Vt_dec

theorem dV_symm (m : Fin 4) (a a' : Fin 2) : dV m a a' = dV m a' a := by
  fin_cases a <;> fin_cases a' <;> simp [dV]
theorem dV_symm' (m : Fin 4) (a a' : Fin 2) : (dV m)ᴴ a a' = (dV m)ᴴ a' a := by
  simp only [conjTranspose_apply]; rw [dV_symm]

/-- `V⁻¹` in the transposed control basis. -/
theorem GVt_ctl (c s : ℝ) : GP q c s (cp q Vqᵀ) =
    ctl (Equiv.refl _) (fun m => (aV m)ᵀ) (fun m => tl q (gl c s (dV m))) :=
  GP_ctl q c s (by rw [transpose_transpose]; exact Vq_u)
    (by rw [← transpose_sum, aV_sum, transpose_one])
    (fun i a i' a' => by
      rw [transpose_apply, V_dec]
      exact Finset.sum_congr rfl fun m _ => by rw [transpose_apply, dV_symm])
    (fun i a i' a' => by
      rw [transpose_apply, Vt_dec]
      exact Finset.sum_congr rfl fun m _ => by rw [transpose_apply, dV_symm'])

variable {q}

theorem gr_mul_congr {c s : ℝ} {Y Z E : Matrix (B q) (B q) ℂ} (h : Y * E = Z * E) :
    gr q c s Y * E = gr q c s Z * E := by
  ext l b
  have e := congrFun (congrFun h (l.1, l.2.2.2)) b
  simp only [Matrix.mul_apply, gr] at e ⊢
  split_ifs
  · rfl
  · simp only [mul_assoc, ← Finset.mul_sum, e]

variable {ι H : Type*} [DecidableEq ι] [Infinite ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N : RegisterNet ι H} {le : Rel N}

theorem switch_graphs (pr : Principles N le) {n : ℕ} {C₁ C₂ : Matrix (Fin n) (Fin n) ℂ}
    (h1 : IsPr C₁) (h2 : IsPr C₂) {c s : ℝ} (hcs : c * c + s * s = 1) (b₀ : B q)
    (mid : UL le (fromBlocks (GP q c s (cp q Uq)) 0 0 C₁) (fromBlocks (GP q c s (cp q Vq)) 0 0 C₂)) :
    UL le (fromBlocks (GP q c s (cp q Uq)) 0 0 C₁)
      (fromBlocks (GP q c s (cp q Vqᵀ)) 0 0 C₂) := by
  intro h π hP hR
  obtain ⟨h', F, hF⟩ := exists_frame pr π (Sum.inl (b₀.1, (), (0, b₀.2)))
  have gU : ∀ m, IsPr (tl q (gl c s (cq (u2 m)))) := fun m =>
    tl_isPr q (gl_isPr hcs (u2_u m).1 (u2_u m).2)
  have gV : ∀ m, IsPr (tl q (gl c s (dV m))) := fun m =>
    tl_isPr q (gl_isPr hcs (dV_u m).1 (dV_u m).2)
  have hRV : IsPr (fromBlocks (GP q c s (cp q Vq)) 0 0 C₂) := by
    refine isPr_blocks ?_ h2
    rw [GV_ctl]; exact ctl_isPr _ aV_fam.tr.tr gV
  have s1 : Eqv le ((F.pres true true true).ev _ hP) ((F.pres false true true).ev _ hP) := by
    have eU : ctl (Equiv.refl _) (fun i => (aU i)ᵀ) (fun m => tl q (gl c s (cq (u2 m)))) =
        GP q c s (cp q Uq) := by rw [aU_tr]; exact (GU_ctl q c s).symm
    have := F.switch1 pr h1 true true true aU_fam gU
    rwa [ev_congr _ (congrArg (fun M => fromBlocks M 0 0 C₁) (GU_ctl q c s).symm) _ hP,
      ev_congr _ (congrArg (fun M => fromBlocks M 0 0 C₁)
        eU) _ hP] at this
  have s2 : Eqv le ((F.pres true true true).ev _ hR) ((F.pres false true true).ev _ hRV) := by
    have := F.switch1 pr h2 true true true aV_fam.tr gV
    rwa [ev_congr _ (congrArg (fun M => fromBlocks M 0 0 C₂) (GVt_ctl q c s).symm) _ hR,
      ev_congr _ (congrArg (fun M => fromBlocks M 0 0 C₂) (GV_ctl q c s).symm) _ hRV] at this
  exact ((((hF _ hP).trans' pr s1).lt pr (mid h' (F.pres false true true) hP hRV)).eqv pr
    (s2.symm' pr)).eqv pr ((hF _ hR).symm' pr)

/-- **FR.** Doublement. **EN.** Doubling. -/
theorem claim_double (pr : Principles N le) {x : ℝ} (x0 : 0 < x) (x1 : x < 1) (hq : 0 < q)
    (hyp : Claim le (1 - x) (4 * q)) : Claim le (1 - x / 2) (8 * q) := by
  intro K _ _ P R C hP hR hC CP CR hc tP tR
  -- paramètres
  obtain ⟨c, s, hcs, hx⟩ : ∃ c s : ℝ, c * c + s * s = 1 ∧ 4 * ((c * c) * (s * s)) = x := by
    have e1 := Real.sqrt_nonneg (1 - x)
    have e2 : √(1 - x) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    have e3 : √(1 - x) * √(1 - x) = 1 - x := Real.mul_self_sqrt (by linarith)
    refine ⟨√((1 + √(1 - x)) / 2), √((1 - √(1 - x)) / 2), ?_, ?_⟩
    · rw [Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt (by linarith)]; ring
    · rw [Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt (by linarith)]
      linear_combination -e3
  have uU : (cp q Uq)ᴴ * cp q Uq = 1 := by rw [cp_H, cp_mul, Uq_u, cp_one]
  have uU' : cp q Uq * (cp q Uq)ᴴ = 1 := by rw [cp_H, cp_mul, Uq_u', cp_one]
  have uV : (cp q Vq)ᴴ * cp q Vq = 1 := by rw [cp_H, cp_mul, Vq_u, cp_one]
  have uW : (cp q Vqᵀ)ᴴ * cp q Vqᵀ = 1 := by
    rw [cp_H, transpose_transpose, cp_mul, Vq_u', cp_one]
  have iU := gr_iso q hcs uU
  have iV := gr_iso q hcs uV
  have iW := gr_iso q hcs uW
  have pU : IsPr (GP q c s (cp q Uq)) := by simpa [GP] using isPr_iso iU isPr_one
  have pW : IsPr (GP q c s (cp q Vqᵀ)) := by simpa [GP] using isPr_iso iW isPr_one
  have tB : (1 : Matrix (B q) (B q) ℂ).trace = 8 * q := by
    rw [trace_one]; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have tU : (GP q c s (cp q Uq)).trace = 8 * q := by
    have := trace_iso (1 : Matrix (B q) (B q) ℂ) iU; rw [Matrix.mul_one, tB] at this; exact this
  have tW : (GP q c s (cp q Vqᵀ)).trace = 8 * q := by
    have := trace_iso (1 : Matrix (B q) (B q) ℂ) iW; rw [Matrix.mul_one, tB] at this; exact this
  refine UL_transfer hP hR hC CP CR pU pW (c := 1 - x / 2) (by linarith) (by linarith) hc ?_
    (r := 8 * q) (g₀ := 0) (g₁ := 24) tP (by simpa using tR) (by push_cast; exact tU)
    (by push_cast; simpa using tW)
    (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]; ring) ?_
  · -- angle du modèle
    set gU := gr q c s (cp q Uq) with hgU
    set gW := gr q c s (cp q Vqᵀ) with hgW
    let n := cp q (Uqᵀ * Vqᵀ)
    have nn : n * n = -1 := by simp only [n]; rw [cp_mul, gadget_antiinvolution, cp_neg, cp_one]
    have k1 : gUᴴ * gW = ((c * c : ℝ) : ℂ) • 1 + ((s * s : ℝ) : ℂ) • n := by
      rw [hgU, hgW, gr_mul, cp_H, cp_mul]
    have k2 : gWᴴ * gU = ((c * c : ℝ) : ℂ) • 1 - ((s * s : ℝ) : ℂ) • n := by
      have : cp q Vqᵀᵀ * cp q Uq = -n := by
        simp only [n]; rw [cp_mul, ← cp_neg, ← gadget_antisym, transpose_mul]
        simp only [transpose_transpose]
      rw [hgU, hgW, gr_mul, cp_H, this, smul_neg, sub_eq_add_neg]
    have k3 : gUᴴ * gW * (gWᴴ * gU) = ((1 - x / 2 : ℝ) : ℂ) • 1 := by
      rw [k1, k2]
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, nn, smul_neg]
      have : (1 - x / 2 : ℝ) = (c * c) * (c * c) + (s * s) * (s * s) := by
        have : (c * c + s * s) * (c * c + s * s) = 1 := by rw [hcs]; ring
        linear_combination -this + hx / 2
      rw [this]; push_cast; module
    change gU * gUᴴ * (gW * gWᴴ) * (gU * gUᴴ) = _ • (gU * gUᴴ)
    calc _ = gU * (gUᴴ * gW * (gWᴴ * gU)) * gUᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [k3, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  · intro n C₁ C₂ h1 h2 h12 ht
    refine switch_graphs pr h1 h2 hcs (0, (0, ⟨0, hq⟩)) ?_
    set gU := gr q c s (cp q Uq) with hgU
    set gV := gr q c s (cp q Vq) with hgV
    let m := cp q (Uqᵀ * Vq)
    have mm : m * m = 1 := by simp only [m]; rw [cp_mul, gadget_involution, cp_one]
    have mH : mᴴ = m := by simp only [m]; rw [cp_H, gadget_sym]
    let Em : Matrix (B q) (B q) ℂ := (1 / 2 : ℂ) • (1 - m)
    let Ep : Matrix (B q) (B q) ℂ := (1 / 2 : ℂ) • (1 + m)
    have half : star (1 / 2 : ℂ) = 1 / 2 := by simp
    have pEm : IsPr Em := by
      refine ⟨by simp only [Em, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, mH, half], ?_⟩
      simp only [Em, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, mm]; module
    have pEp : IsPr Ep := by
      refine ⟨by simp only [Ep, conjTranspose_smul, conjTranspose_add, conjTranspose_one, mH, half], ?_⟩
      simp only [Ep, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one, mm]; module
    have EE : Ep * Em = 0 := by
      simp only [Ep, Em, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, mm]; module
    have Es : Em + Ep = 1 := by simp only [Ep, Em]; module
    have mEm : m * Em = -Em := by
      simp only [Em, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, mm]; module
    have mEp : m * Ep = Ep := by
      simp only [Ep, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, mm]; module
    have UV : cp q Uq * Ep = cp q Vq * Ep := by
      calc cp q Uq * Ep = cp q Uq * (m * Ep) := by rw [mEp]
        _ = (cp q Uq * (cp q Uq)ᴴ) * cp q Vq * Ep := by
            simp only [m]; rw [cp_H, cp_mul, cp_mul, ← Matrix.mul_assoc, cp_mul, Matrix.mul_assoc]
        _ = _ := by rw [uU', Matrix.one_mul]
    have gEp : gU * Ep = gV * Ep := gr_mul_congr UV
    have pp : gU * Ep * gUᴴ = gV * Ep * gVᴴ := by
      have e1 : gU * Ep * gUᴴ = (gU * Ep) * (gU * Ep)ᴴ := by
        rw [conjTranspose_mul, pEp.1]
        calc _ = gU * (Ep * Ep) * gUᴴ := by rw [pEp.2]
          _ = _ := by simp only [Matrix.mul_assoc]
      have e2 : gV * Ep * gVᴴ = (gV * Ep) * (gV * Ep)ᴴ := by
        rw [conjTranspose_mul, pEp.1]
        calc _ = gV * (Ep * Ep) * gVᴴ := by rw [pEp.2]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [e1, e2, gEp]
    have tEm : Em.trace = 4 * q := by
      have : m.trace = 0 := by simp only [m]; rw [cp_trace, gadget_trace]; simp
      simp only [Em, trace_smul, trace_sub, tB, this, smul_eq_mul]; ring
    have k1 : gUᴴ * gV = ((c * c : ℝ) : ℂ) • 1 + ((s * s : ℝ) : ℂ) • m := by
      rw [hgU, hgV, gr_mul, cp_H, cp_mul]
    have k2 : gVᴴ * gU = ((c * c : ℝ) : ℂ) • 1 + ((s * s : ℝ) : ℂ) • m := by
      have := congrArg conjTranspose k1
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_add,
        conjTranspose_smul, conjTranspose_one, mH, RCLike.star_def, Complex.conj_ofReal] using this
    have k3 : ∀ k : Matrix (B q) (B q) ℂ, k = ((c * c : ℝ) : ℂ) • 1 + ((s * s : ℝ) : ℂ) • m →
        k * Em = ((c * c - s * s : ℝ) : ℂ) • Em := fun k hk => by
      rw [hk, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, mEm]
      push_cast; module
    have h21 : C₁ * (C₂ - C₁) = 0 := by
      have : C₁ * C₂ = C₁ := by
        have := congrArg conjTranspose h12
        rwa [conjTranspose_mul, h1.1, h2.1] at this
      rw [Matrix.mul_sub, this, h1.2, sub_self]
    have key := hyp (Lq q ⊕ Fin n) (fromBlocks (gU * Em * gUᴴ) 0 0 0)
      (fromBlocks (gV * Em * gVᴴ) 0 0 (C₂ - C₁)) (fromBlocks (gU * Ep * gUᴴ) 0 0 C₁)
      (isPr_blocks (isPr_iso iU pEm) ⟨conjTranspose_zero, Matrix.mul_zero _⟩)
      (isPr_blocks (isPr_iso iV pEm) (h1.sub h2 h12)) (isPr_blocks (isPr_iso iU pEp) h1) ?_ ?_ ?_ ?_ ?_
    · have a1 : fromBlocks (gU * Em * gUᴴ) 0 0 0 + fromBlocks (gU * Ep * gUᴴ) 0 0 C₁ =
          fromBlocks (GP q c s (cp q Uq)) 0 0 C₁ := by
        rw [fromBlocks_add, ← Matrix.add_mul, ← Matrix.mul_add, Es, Matrix.mul_one]
        simp only [add_zero, zero_add]; rfl
      have a2 : fromBlocks (gV * Em * gVᴴ) 0 0 (C₂ - C₁) + fromBlocks (gU * Ep * gUᴴ) 0 0 C₁ =
          fromBlocks (GP q c s (cp q Vq)) 0 0 C₂ := by
        rw [pp, fromBlocks_add, ← Matrix.add_mul, ← Matrix.mul_add, Es, Matrix.mul_one]
        simp only [add_zero, sub_add_cancel]; rfl
      rwa [a1, a2] at key
    · rw [fromBlocks_multiply]
      have : gU * Ep * gUᴴ * (gU * Em * gUᴴ) = 0 := by
        calc _ = gU * (Ep * (gUᴴ * gU) * Em) * gUᴴ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [iU, Matrix.mul_one, EE, Matrix.mul_zero, Matrix.zero_mul]
      rw [this]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_zero]
    · rw [pp, fromBlocks_multiply]
      have : gV * Ep * gVᴴ * (gV * Em * gVᴴ) = 0 := by
        calc _ = gV * (Ep * (gVᴴ * gV) * Em) * gVᴴ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [iV, Matrix.mul_one, EE, Matrix.mul_zero, Matrix.zero_mul]
      rw [this, h21]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_zero]
    · rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
      have : gU * Em * gUᴴ * (gV * Em * gVᴴ) * (gU * Em * gUᴴ) =
          ((1 - x : ℝ) : ℂ) • (gU * Em * gUᴴ) := by
        calc _ = gU * Em * (gUᴴ * gV * Em) * (gVᴴ * gU * Em) * gUᴴ := by
              simp only [Matrix.mul_assoc]
          _ = (((c * c - s * s : ℝ) : ℂ) * ((c * c - s * s : ℝ) : ℂ)) • (gU * (Em * Em * Em) * gUᴴ) := by
              rw [k3 _ k1, k3 _ k2]
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          _ = _ := by
              rw [pEm.2, pEm.2]; congr 1
              rw [← Complex.ofReal_mul]; congr 1
              have : (c * c + s * s) * (c * c + s * s) = 1 := by rw [hcs]; ring
              linear_combination this - hx
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, smul_zero, this]
    · rw [trace_fromBlocks, trace_iso Em iU, tEm, trace_zero]; push_cast; ring
    · rw [trace_fromBlocks, trace_iso Em iV, tEm, ht]; push_cast; ring

end EverettianProbability.OrdinalBorn
