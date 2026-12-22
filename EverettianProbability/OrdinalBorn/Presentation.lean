import EverettianProbability.OrdinalBorn.ControlSwitch
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Basis

/-!
**FR.** Unités matricielles locales et présentations : un secteur où l'état est
maximalement corrélé entre deux régions, plus une partie commune extérieure.
Une présentation tirée en arrière par une isométrie est encore une présentation,
ce qui remplace tout transport par conjugaison.

**EN.** Local matrix units and presentations: a sector on which the state is
maximally correlated between two regions, plus an outside common part. Pulling a
presentation back along an isometry gives a presentation, which replaces any
transport by conjugation.
-/

set_option linter.unusedSectionVars false

noncomputable section

open scoped InnerProductSpace
open Matrix

namespace EverettianProbability.OrdinalBorn

variable {ι H : Type*} [DecidableEq ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N : RegisterNet ι H}

/-- **FR.** Projection matricielle. **EN.** Matrix projection. -/
def IsPr {K : Type*} [Fintype K] (P : Matrix K K ℂ) : Prop := Pᴴ = P ∧ P * P = P

theorem cT_comm {m n : Type*} (P : Matrix m n ℂ) : Pᵀᴴ = Pᴴᵀ := rfl

theorem IsPr.transpose {K : Type*} [Fintype K] {P : Matrix K K ℂ} (h : IsPr P) : IsPr Pᵀ := by
  refine ⟨?_, ?_⟩
  · rw [cT_comm]; exact congrArg _ h.1
  · rw [← transpose_mul, h.2]

/-- **FR.** Unités matricielles locales. **EN.** Local matrix units. -/
structure MU (N : RegisterNet ι H) {K : Type*} [DecidableEq K] (S : Finset ι)
    (A : K → K → H →L[ℂ] H) : Prop where
  mem : ∀ k l, A k l ∈ N.loc S
  st : ∀ k l, star (A k l) = A l k
  mul : ∀ k l m n, A k l * A m n = if l = m then A k n else 0

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- **FR.** Opérateur associé à une matrice. **EN.** Operator attached to a matrix. -/
def op (A : K → K → H →L[ℂ] H) (P : Matrix K K ℂ) : H →L[ℂ] H := ∑ k, ∑ l, P k l • A k l

section Op
variable {S : Finset ι} {A : K → K → H →L[ℂ] H}

omit [DecidableEq K] in
theorem op_apply (P : Matrix K K ℂ) (v : H) : op A P v = ∑ k, ∑ l, P k l • A k l v := by
  simp only [op, _root_.sum_apply, _root_.smul_apply]

omit [DecidableEq K] in
theorem op_add (P Q : Matrix K K ℂ) : op A (P + Q) = op A P + op A Q := by
  simp only [op, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

omit [DecidableEq K] in
theorem op_sub (P Q : Matrix K K ℂ) : op A (P - Q) = op A P - op A Q := by
  simp only [op, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem op_single (k l : K) : op A (Matrix.single k l (1 : ℂ)) = A k l := by
  simp only [op]
  rw [Finset.sum_eq_single k, Finset.sum_eq_single l]
  · simp
  · intro b _ hb; rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hb), zero_smul]
  · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun x _ => by
      rw [Matrix.single_apply_of_row_ne (Ne.symm hb), zero_smul]
  · simp

variable (hA : MU N S A)
include hA

theorem op_mem (P : Matrix K K ℂ) : op A P ∈ N.loc S :=
  sum_mem fun k _ => sum_mem fun l _ => (N.loc S).smul_mem (hA.mem k l) _

theorem op_star (P : Matrix K K ℂ) : star (op A P) = op A Pᴴ := by
  simp only [op, star_sum, star_smul, hA.st, conjTranspose_apply]
  exact Finset.sum_comm

theorem op_mul (P Q : Matrix K K ℂ) : op A P * op A Q = op A (P * Q) := by
  rw [op, op, op, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  simp only [Matrix.mul_apply, Finset.sum_smul]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single l]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [smul_mul_smul_comm, hA.mul, if_pos rfl]
  · intro m _ hm
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun n _ => by
      rw [smul_mul_smul_comm, hA.mul, if_neg (Ne.symm hm), smul_zero]
  · intro hl; exact absurd (Finset.mem_univ l) hl
end Op

/-- **FR.** Présentation. **EN.** Presentation. -/
structure Pres (N : RegisterNet ι H) (h : Hist N) (K : Type*) [Fintype K] [DecidableEq K] where
  S : Finset ι
  S' : Finset ι
  A : K → K → H →L[ℂ] H
  B : K → K → H →L[ℂ] H
  Z : H →L[ℂ] H
  Z' : H →L[ℂ] H
  dis : Disjoint S S'
  mA : MU N S A
  mB : MU N S' B
  AB : ∀ k l, A k l (state N h) = B l k (state N h)
  ne : ∀ k, A k k (state N h) ≠ 0
  Zm : Z ∈ N.loc S
  Zs : star Z = Z
  Zi : Z * Z = Z
  ZA : ∀ k l, Z * A k l = 0
  Zm' : Z' ∈ N.loc S'
  Zs' : star Z' = Z'
  Zi' : Z' * Z' = Z'
  ZB : ∀ k l, Z' * B k l = 0
  ZZ : Z (state N h) = Z' (state N h)

namespace Pres
variable {h : Hist N} (π : Pres N h K)

theorem AZ (k l : K) : π.A k l * π.Z = 0 := by
  have := congrArg star (π.ZA l k)
  simpa only [star_mul, π.mA.st, π.Zs, star_zero] using this

theorem BZ (k l : K) : π.B k l * π.Z' = 0 := by
  have := congrArg star (π.ZB l k)
  simpa only [star_mul, π.mB.st, π.Zs', star_zero] using this

theorem op_state (P : Matrix K K ℂ) :
    op π.A P (state N h) = op π.B Pᵀ (state N h) := by
  rw [op_apply, op_apply, Finset.sum_comm]
  simp only [π.AB, Matrix.transpose_apply]

/-- **FR.** Échange des deux côtés. **EN.** Exchange of the two sides. -/
def flip : Pres N h K where
  S := π.S'
  S' := π.S
  A := π.B
  B := π.A
  Z := π.Z'
  Z' := π.Z
  dis := π.dis.symm
  mA := π.mB
  mB := π.mA
  AB k l := (π.AB l k).symm
  ne k := by rw [← π.AB]; exact π.ne k
  Zm := π.Zm'
  Zs := π.Zs'
  Zi := π.Zi'
  ZA := π.ZB
  Zm' := π.Zm
  Zs' := π.Zs
  Zi' := π.Zi
  ZB := π.ZA
  ZZ := π.ZZ.symm

theorem opZ_sa {P : Matrix K K ℂ} (hP : IsPr P) : star (op π.A P + π.Z) = op π.A P + π.Z := by
  rw [star_add, op_star π.mA, hP.1, π.Zs]

theorem opZ_idem {P : Matrix K K ℂ} (hP : IsPr P) :
    (op π.A P + π.Z) * (op π.A P + π.Z) = op π.A P + π.Z := by
  have a : op π.A P * π.Z = 0 := by
    simp only [op, Finset.sum_mul, smul_mul_assoc, π.AZ, smul_zero, Finset.sum_const_zero]
  have b : π.Z * op π.A P = 0 := by
    simp only [op, Finset.mul_sum, mul_smul_comm, π.ZA, smul_zero, Finset.sum_const_zero]
  rw [add_mul, mul_add, mul_add, op_mul π.mA, hP.2, a, b, π.Zi, add_zero, zero_add]

/-- **FR.** Événement associé à une projection matricielle.
**EN.** Event attached to a matrix projection. -/
def ev (P : Matrix K K ℂ) (hP : IsPr P) : Ev N h where
  S := π.S
  P := op π.A P + π.Z
  mem := add_mem (op_mem π.mA P) π.Zm
  sa := π.opZ_sa hP
  idem := π.opZ_idem hP
  copy := ⟨π.S', op π.B Pᵀ + π.Z', π.dis, add_mem (op_mem π.mB _) π.Zm',
    π.flip.opZ_sa hP.transpose, π.flip.opZ_idem hP.transpose, by
      rw [_root_.add_apply, _root_.add_apply, π.op_state, π.ZZ]⟩

theorem op_ne {R : Matrix K K ℂ} (hR : R ≠ 0) : op π.A R (state N h) ≠ 0 := by
  intro h0
  apply hR
  ext k l
  have e1 : op π.B Rᵀ (state N h) = 0 := by rw [← op_state, h0]
  -- B k l · op B Rᵀ · B k k
  have e2 : op π.A (R * Matrix.single l k (1 : ℂ)) (state N h) = 0 := by
    rw [op_state, transpose_mul, ← op_mul π.mB, mul_apply_eq_comp, e1, map_zero]
  have e3 : op π.A (Matrix.single k k (1 : ℂ) * (R * Matrix.single l k (1 : ℂ))) (state N h) = 0 := by
    rw [← op_mul π.mA, mul_apply_eq_comp, e2, map_zero]
  have e4 : Matrix.single k k (1 : ℂ) * (R * Matrix.single l k (1 : ℂ)) = R k l • Matrix.single k k (1 : ℂ) := by
    rw [← mul_assoc, Matrix.single_mul_mul_single, Matrix.smul_single]; simp
  rw [e4] at e3
  have e5 : op π.A (R k l • Matrix.single k k (1 : ℂ)) = R k l • π.A k k := by
    rw [← op_single (A := π.A) k k]
    simp only [op, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  rw [e5, _root_.smul_apply] at e3
  exact (smul_eq_zero.1 e3).resolve_right (π.ne k)

variable {le : Rel N} (pr : Principles N le)
include pr

theorem dom {P Q : Matrix K K ℂ} (hP : IsPr P) (hQ : IsPr Q) (hQP : Q * P = P) (hne : Q ≠ P) :
    Lt le (π.ev P hP) (π.ev Q hQ) := by
  refine pr.dom _ _ rfl ?_ ?_
  · change (op π.A Q + π.Z) * (op π.A P + π.Z) = op π.A P + π.Z
    have a : op π.A Q * π.Z = 0 := by
      simp only [op, Finset.sum_mul, smul_mul_assoc, π.AZ, smul_zero, Finset.sum_const_zero]
    have b : π.Z * op π.A P = 0 := by
      simp only [op, Finset.mul_sum, mul_smul_comm, π.ZA, smul_zero, Finset.sum_const_zero]
    rw [add_mul, mul_add, mul_add, op_mul π.mA, hQP, a, b, π.Zi, add_zero, zero_add]
  · change (op π.A Q + π.Z - (op π.A P + π.Z)) (state N h) ≠ 0
    rw [add_sub_add_right_eq_sub, ← op_sub]
    exact π.op_ne (sub_ne_zero.2 hne)

theorem flip_eqv {P : Matrix K K ℂ} (hP : IsPr P) :
    Eqv le (π.ev P hP) (π.flip.ev Pᵀ hP.transpose) :=
  corr_eqv pr _ _ π.dis (by
    change (op π.A P + π.Z) _ = (op π.B Pᵀ + π.Z') _
    rw [_root_.add_apply, _root_.add_apply, π.op_state, π.ZZ])
end Pres

section Pull
variable {K' : Type*} [Fintype K'] [DecidableEq K'] {h : Hist N}

theorem op_pull {A : K → K → H →L[ℂ] H} (V : Matrix K K' ℂ) (M : Matrix K' K' ℂ) :
    op (fun j j' => op A (V * Matrix.single j j' (1 : ℂ) * Vᴴ)) M = op A (V * M * Vᴴ) := by
  have : V * M * Vᴴ = ∑ j, ∑ j', M j j' • (V * Matrix.single j j' (1 : ℂ) * Vᴴ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this]
  simp only [op, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_smul, Finset.smul_sum,
    smul_eq_mul, mul_smul]
  calc _ = ∑ j, ∑ k, ∑ j', ∑ l, M j j' • (V * Matrix.single j j' (1 : ℂ) * Vᴴ) k l • A k l :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ j', ∑ l, M j j' • (V * Matrix.single j j' (1 : ℂ) * Vᴴ) k l • A k l :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        calc _ = ∑ j, ∑ l, ∑ j', M j j' • (V * Matrix.single j j' (1 : ℂ) * Vᴴ) k l • A k l :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = _ := Finset.sum_comm

theorem mu_pull {S : Finset ι} {A : K → K → H →L[ℂ] H} (hA : MU N S A) (V : Matrix K K' ℂ)
    (hV : Vᴴ * V = 1) : MU N S (fun j j' => op A (V * Matrix.single j j' (1 : ℂ) * Vᴴ)) where
  mem _ _ := op_mem hA _
  st j j' := by
    rw [op_star hA]; congr 1
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_single, star_one,
      Matrix.mul_assoc]
  mul j j' k k' := by
    rw [op_mul hA]
    have : V * Matrix.single j j' (1 : ℂ) * Vᴴ * (V * Matrix.single k k' (1 : ℂ) * Vᴴ) =
        V * (Matrix.single j j' (1 : ℂ) * (Vᴴ * V) * Matrix.single k k' (1 : ℂ)) * Vᴴ := by
      simp only [Matrix.mul_assoc]
    rw [this, hV, Matrix.mul_one]
    split_ifs with e
    · subst e; rw [Matrix.single_mul_single_same, mul_one]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ e, Matrix.mul_zero, Matrix.zero_mul]
      simp [op]

theorem mu_pull' {S : Finset ι} {B : K → K → H →L[ℂ] H} (hB : MU N S B) (V : Matrix K K' ℂ)
    (hV : Vᴴ * V = 1) : MU N S (fun j j' => op B (V * Matrix.single j' j (1 : ℂ) * Vᴴ)ᵀ) where
  mem _ _ := op_mem hB _
  st j j' := by
    rw [op_star hB]; congr 1
    rw [cT_comm]; congr 1
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_single, star_one,
      Matrix.mul_assoc]
  mul j j' k k' := by
    rw [op_mul hB, ← transpose_mul]
    have : V * Matrix.single k' k (1 : ℂ) * Vᴴ * (V * Matrix.single j' j (1 : ℂ) * Vᴴ) =
        V * (Matrix.single k' k (1 : ℂ) * (Vᴴ * V) * Matrix.single j' j (1 : ℂ)) * Vᴴ := by
      simp only [Matrix.mul_assoc]
    rw [this, hV, Matrix.mul_one]
    split_ifs with e
    · subst e; rw [Matrix.single_mul_single_same, mul_one]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm e), Matrix.mul_zero, Matrix.zero_mul]
      simp [op]

/-- **FR.** Présentation tirée en arrière par une isométrie.
**EN.** Presentation pulled back along an isometry. -/
def Pres.pull (π : Pres N h K) (V : Matrix K K' ℂ) (hV : Vᴴ * V = 1) : Pres N h K' where
  S := π.S
  S' := π.S'
  A := fun j j' => op π.A (V * Matrix.single j j' (1 : ℂ) * Vᴴ)
  B := fun j j' => op π.B (V * Matrix.single j' j (1 : ℂ) * Vᴴ)ᵀ
  Z := π.Z
  Z' := π.Z'
  dis := π.dis
  mA := mu_pull π.mA V hV
  mB := mu_pull' π.mB V hV
  AB j j' := π.op_state _
  ne j := by
    refine π.op_ne fun h0 => ?_
    have h1 : Vᴴ * (V * Matrix.single j j (1 : ℂ) * Vᴴ) * V = Matrix.single j j (1 : ℂ) := by
      calc _ = (Vᴴ * V) * Matrix.single j j (1 : ℂ) * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hV, Matrix.one_mul, Matrix.mul_one]
    rw [h0, Matrix.mul_zero, Matrix.zero_mul] at h1
    have := congrFun (congrFun h1 j) j
    simp at this
  Zm := π.Zm
  Zs := π.Zs
  Zi := π.Zi
  ZA j j' := by
    simp only [op, Finset.mul_sum, mul_smul_comm, π.ZA, smul_zero, Finset.sum_const_zero]
  Zm' := π.Zm'
  Zs' := π.Zs'
  Zi' := π.Zi'
  ZB j j' := by
    simp only [op, Finset.mul_sum, mul_smul_comm, π.ZB, smul_zero, Finset.sum_const_zero]
  ZZ := π.ZZ
end Pull

theorem Ev.ext' {h : Hist N} {E F : Ev N h} (a : E.S = F.S) (b : E.P = F.P) : E = F := by
  cases E; cases F; cases a; cases b; rfl

/-- **FR.** Comparaison universelle : elle vaut dans toute présentation de toute histoire.
**EN.** Universal comparison: it holds in every presentation of every history. -/
def UL (le : Rel N) (P Q : Matrix K K ℂ) : Prop :=
  ∀ (h : Hist N) (π : Pres N h K) (hP : IsPr P) (hQ : IsPr Q), Lt le (π.ev P hP) (π.ev Q hQ)

theorem IsPr.conj {K' : Type*} [Fintype K'] [DecidableEq K'] {P : Matrix K K ℂ} (h : IsPr P)
    {V : Matrix K K' ℂ} (hV : V * Vᴴ = 1) : IsPr (Vᴴ * P * V) := by
  refine ⟨?_, ?_⟩
  · simp only [conjTranspose_mul, conjTranspose_conjTranspose, h.1, Matrix.mul_assoc]
  · calc Vᴴ * P * V * (Vᴴ * P * V) = Vᴴ * (P * (V * Vᴴ) * P) * V := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one, h.2]

theorem UL.of_conj {K' : Type*} [Fintype K'] [DecidableEq K'] {le : Rel N}
    {P Q : Matrix K K ℂ} (V : Matrix K K' ℂ) (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1)
    (H' : UL le (Vᴴ * P * V) (Vᴴ * Q * V)) : UL le P Q := by
  intro h π hP hQ
  have key : ∀ (R : Matrix K K ℂ) (hR : IsPr R),
      π.ev R hR = (π.pull V h1).ev (Vᴴ * R * V) (hR.conj h2) := fun R hR => by
    refine Ev.ext' rfl ?_
    change op π.A R + π.Z = op (fun j j' => op π.A (V * Matrix.single j j' (1 : ℂ) * Vᴴ)) _ + π.Z
    rw [op_pull]
    congr 2
    calc R = (V * Vᴴ) * R * (V * Vᴴ) := by rw [h2, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [key P hP, key Q hQ]
  exact H' h _ _ _

theorem UL.trans {le : Rel N} (pr : Principles N le) {P Q R : Matrix K K ℂ} (hQ : IsPr Q)
    (a : UL le P Q) (b : UL le Q R) : UL le P R :=
  fun h π hP hR => (a h π hP hQ).trans' pr (b h π hQ hR)

end EverettianProbability.OrdinalBorn
