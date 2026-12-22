import EverettianProbability.OrdinalBorn.Frame
import EverettianProbability.OrdinalBorn.Pairs
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
**FR.** Les trois changements de partage utilisés dans un cadre : premier
registre, deux premiers registres, second registre.

**EN.** The three control switches used inside a frame: first register, first two
registers, second register.
-/

set_option linter.unusedSectionVars false

noncomputable section

open scoped InnerProductSpace Kronecker
open Matrix

namespace EverettianProbability.OrdinalBorn

variable {ι H : Type*} [DecidableEq ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N : RegisterNet ι H}

/-- **FR.** Projection contrôlée. **EN.** Controlled projection. -/
def ctl {Ka Ua Va I : Type*} [Fintype I] (e : Ka ≃ Ua × Va) (α : I → Matrix Ua Ua ℂ)
    (lam : I → Matrix Va Va ℂ) : Matrix Ka Ka ℂ := (∑ i, α i ⊗ₖ lam i).submatrix e e

section Ctl
variable {Ka Ua Va I : Type*} [Fintype Ka] [Fintype Ua] [Fintype Va] [Fintype I] [DecidableEq I]
  (e : Ka ≃ Ua × Va) {α : I → Matrix Ua Ua ℂ} {lam : I → Matrix Va Va ℂ}

omit [Fintype Ka] [Fintype Ua] [Fintype Va] [DecidableEq I] in
theorem ctl_apply (k l : Ka) :
    ctl e α lam k l = ∑ i, α i (e k).1 (e l).1 * lam i (e k).2 (e l).2 := by
  simp [ctl, Matrix.sum_apply, kroneckerMap_apply]

theorem ctl_isPr (hα : CtrlFam α) (hl : ∀ i, IsPr (lam i)) : IsPr (ctl e α lam) := by
  refine ⟨?_, ?_⟩
  · ext k l
    simp only [conjTranspose_apply, ctl_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := congrFun (congrFun (hα.sa i) (e k).1) (e l).1
    have h2 := congrFun (congrFun (hl i).1 (e k).2) (e l).2
    simp only [conjTranspose_apply] at h1 h2
    rw [h1, h2]
  · simp only [ctl]
    rw [submatrix_mul_equiv]
    congr 1
    simp only [Matrix.sum_mul, Matrix.mul_sum, ← mul_kronecker_mul, hα.mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl, (hl i).2]
    · intro j _ hj
      simp [hj, Ne.symm hj]
    · simp
end Ctl

theorem isPr_blocks {K L : Type*} [Fintype K] [Fintype L] {P : Matrix K K ℂ} {C : Matrix L L ℂ}
    (hP : IsPr P) (hC : IsPr C) : IsPr (fromBlocks P 0 0 C) := by
  refine ⟨?_, ?_⟩
  · rw [fromBlocks_conjTranspose, hP.1, hC.1, conjTranspose_zero, conjTranspose_zero]
  · rw [fromBlocks_multiply, hP.2, hC.2]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

variable {X Y W J : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]

namespace Frame
variable {h : Hist N} (F : Frame N h X Y W J)

theorem e_ne {i : ι} {m n m' n' : ℕ} (hn : n ≠ m') : N.e i m n * N.e i m' n' = 0 := by
  rw [N.e_mul, if_neg hn]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq W] [DecidableEq J] in
theorem ds {i i' : Fin 3} {b b' : Bool} (d : i ≠ i' ∨ b ≠ b') : F.s i b ≠ F.s i' b' := by
  intro e
  obtain ⟨rfl, rfl⟩ := F.inj _ _ _ _ e
  simp at d

omit [DecidableEq X] [DecidableEq Y] [DecidableEq W] [DecidableEq J] in
theorem cmo {i i' : Fin 3} {b b' : Bool} (d : i ≠ i' ∨ b ≠ b') (m n p q : ℕ) :
    N.e (F.s i b) m n * N.e (F.s i' b') p q = N.e (F.s i' b') p q * N.e (F.s i b) m n :=
  N.comm (Finset.disjoint_singleton.2 (F.ds d)) (N.e_mem _ _ _) (N.e_mem _ _ _)

/-- Two-site matrix units. -/
theorem two {C D : Type*} [DecidableEq C] [DecidableEq D] {i i' : Fin 3} {b b' : Bool}
    (d : i ≠ i' ∨ b ≠ b') {c : C → ℕ} (hc : Function.Injective c) {c' : D → ℕ}
    (hc' : Function.Injective c') : MU N ({F.s i b} ∪ {F.s i' b'})
      (fun p q : C × D => N.e (F.s i b) (c p.1) (c q.1) * N.e (F.s i' b') (c' p.2) (c' q.2)) :=
  ((siteMU N _).comp c hc).prod ((siteMU N _).comp c' hc') (Finset.disjoint_singleton.2 (F.ds d))

theorem twoP {i i' : Fin 3} {b b' : Bool} (d : i ≠ i' ∨ b ≠ b') (m m' : ℕ) :
    N.e (F.s i b) m m * N.e (F.s i' b') m' m' ∈ N.loc ({F.s i b} ∪ {F.s i' b'}) ∧
    star (N.e (F.s i b) m m * N.e (F.s i' b') m' m') = N.e (F.s i b) m m * N.e (F.s i' b') m' m' ∧
    N.e (F.s i b) m m * N.e (F.s i' b') m' m' * (N.e (F.s i b) m m * N.e (F.s i' b') m' m') =
      N.e (F.s i b) m m * N.e (F.s i' b') m' m' := by
  have M := (siteMU N (F.s i b)).prod (siteMU N (F.s i' b')) (Finset.disjoint_singleton.2 (F.ds d))
  have h1 := M.mem (m, m') (m, m')
  have h2 := M.st (m, m') (m, m')
  have h3 := M.mul (m, m') (m, m') (m, m') (m, m')
  exact ⟨h1, h2, by simpa using h3⟩

theorem twoZ {i i' : Fin 3} {b b' : Bool} (d : i ≠ i' ∨ b ≠ b') {m m' p p' q q' : ℕ}
    (h : (m, m') ≠ (p, p')) :
    N.e (F.s i b) m m * N.e (F.s i' b') m' m' * (N.e (F.s i b) p q * N.e (F.s i' b') p' q') = 0 := by
  have M := (siteMU N (F.s i b)).prod (siteMU N (F.s i' b')) (Finset.disjoint_singleton.2 (F.ds d))
  have h3 := M.mul (m, m') (m, m') (p, p') (q, q')
  rw [if_neg h] at h3
  exact h3

theorem cxi : Function.Injective (cx (X := X)) := fun _ _ h => cx_inj.1 h
theorem cwi : Function.Injective (cw (W := X)) := fun _ _ h => cw_inj.1 h
theorem cji : Function.Injective (cj (J := X)) := fun _ _ h => cj_inj.1 h

/-- Evaluation tactic for the frame state. -/
macro "frame_eval" F:term : tactic => `(tactic|
  (rw [Frame.eq $F]
   simp only [mul_apply_eq_comp, map_add, map_sum, act1, act2, act3, act4, act5, act6,
      Frame.acto $F _ (cw_ne0 _), Frame.acto $F _ (cj_ne0 _), Frame.acto $F _ (cx_ne0 _),
      Frame.acto $F _ (show (3 : ℕ) ≠ 0 by decide), Frame.acto $F _ (show (1 : ℕ) ≠ 0 by decide),
      apply_ite, map_zero, cx_inj, cw_inj, cj_inj, cx_ne1, (cx_ne1 _).symm, cw_ne_cj,
      (cw_ne_cj _ _).symm, cw_ne3, cj_ne3, (cw_ne3 _).symm, (cj_ne3 _).symm,
      Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      if_false, Finset.sum_const_zero, add_zero, zero_add, Bool.not_true, Bool.not_false, ite_self]))

def cut1 (p q r : Bool) : Cut N h J X (Y × W) where
  R₁ := {F.s 0 p}
  R₁' := {F.s 0 (!p)}
  R₂ := {F.s 1 q} ∪ {F.s 2 r}
  R₂' := {F.s 1 (!q)} ∪ {F.s 2 (!r)}
  f := fun x x' => N.e (F.s 0 p) (cx x) (cx x')
  f' := fun x x' => N.e (F.s 0 (!p)) (cx x) (cx x')
  fi := N.e (F.s 0 p) 1 1
  fi' := N.e (F.s 0 (!p)) 1 1
  g := fun a b => N.e (F.s 1 q) (cx a.1) (cx b.1) * N.e (F.s 2 r) (cw a.2) (cw b.2)
  g' := fun a b => N.e (F.s 1 (!q)) (cx a.1) (cx b.1) * N.e (F.s 2 (!r)) (cw a.2) (cw b.2)
  gJ := fun j j' => N.e (F.s 1 q) 1 1 * N.e (F.s 2 r) (cj j) (cj j')
  gJ' := fun j j' => N.e (F.s 1 (!q)) 1 1 * N.e (F.s 2 (!r)) (cj j) (cj j')
  gz := N.e (F.s 1 q) 1 1 * N.e (F.s 2 r) 3 3
  gz' := N.e (F.s 1 (!q)) 1 1 * N.e (F.s 2 (!r)) 3 3
  d11 := by simpa using F.neb _ _
  d12 := by simp [F.ds]
  d12' := by simp [F.ds]
  d1'2 := by simp [F.ds]
  d1'2' := by simp [F.ds]
  d22 := by
    simp only [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_singleton]
    exact ⟨⟨F.neb _ _, F.ne' (by decide) _ _⟩, F.ne' (by decide) _ _, F.neb _ _⟩
  mf := (siteMU N _).comp _ cxi
  mf' := (siteMU N _).comp _ cxi
  mg := F.two (Or.inl (by decide)) cxi cwi
  mg' := F.two (Or.inl (by decide)) cxi cwi
  mJ := (F.two (C := Unit) (D := J) (Or.inl (by decide)) (c := fun _ => 1) (fun _ _ _ => rfl) cji).comp
    (fun j => ((), j)) (fun _ _ e => (Prod.ext_iff.1 e).2)
  mJ' := (F.two (C := Unit) (D := J) (Or.inl (by decide)) (c := fun _ => 1) (fun _ _ _ => rfl) cji).comp
    (fun j => ((), j)) (fun _ _ e => (Prod.ext_iff.1 e).2)
  pfi := ⟨N.e_mem _ _ _, N.e_star _ _ _, by rw [N.e_mul, if_pos rfl], fun _ _ =>
    e_ne (cx_ne1 _).symm⟩
  pfi' := ⟨N.e_mem _ _ _, N.e_star _ _ _, by rw [N.e_mul, if_pos rfl], fun _ _ =>
    e_ne (cx_ne1 _).symm⟩
  pgz := ⟨(F.twoP (Or.inl (by decide)) 1 3).1, (F.twoP (Or.inl (by decide)) 1 3).2.1, (F.twoP (Or.inl (by decide)) 1 3).2.2,
    fun _ _ => F.twoZ (Or.inl (by decide)) (by simp [(cj_ne3 _).symm])⟩
  pgz' := ⟨(F.twoP (Or.inl (by decide)) 1 3).1, (F.twoP (Or.inl (by decide)) 1 3).2.1, (F.twoP (Or.inl (by decide)) 1 3).2.2,
    fun _ _ => F.twoZ (Or.inl (by decide)) (by simp [(cj_ne3 _).symm])⟩
  r1 := fun u u' => by cases p <;> frame_eval F
  r1i := by cases p <;> frame_eval F
  r2 := fun u v v' => by cases p <;> cases q <;> cases r <;> frame_eval F
  r2J := fun j j' => by cases p <;> cases q <;> cases r <;> frame_eval F
  r2z := by cases p <;> cases q <;> cases r <;> frame_eval F

def cut12 (p q r : Bool) : Cut N h J (X × Y) W where
  R₁ := {F.s 0 p} ∪ {F.s 1 q}
  R₁' := {F.s 0 (!p)} ∪ {F.s 1 (!q)}
  R₂ := {F.s 2 r}
  R₂' := {F.s 2 (!r)}
  f := fun a b => N.e (F.s 0 p) (cx a.1) (cx b.1) * N.e (F.s 1 q) (cx a.2) (cx b.2)
  f' := fun a b => N.e (F.s 0 (!p)) (cx a.1) (cx b.1) * N.e (F.s 1 (!q)) (cx a.2) (cx b.2)
  fi := N.e (F.s 0 p) 1 1 * N.e (F.s 1 q) 1 1
  fi' := N.e (F.s 0 (!p)) 1 1 * N.e (F.s 1 (!q)) 1 1
  g := fun w w' => N.e (F.s 2 r) (cw w) (cw w')
  g' := fun w w' => N.e (F.s 2 (!r)) (cw w) (cw w')
  gJ := fun j j' => N.e (F.s 2 r) (cj j) (cj j')
  gJ' := fun j j' => N.e (F.s 2 (!r)) (cj j) (cj j')
  gz := N.e (F.s 2 r) 3 3
  gz' := N.e (F.s 2 (!r)) 3 3
  d11 := by
    simp only [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_singleton]
    exact ⟨⟨F.neb _ _, F.ne' (by decide) _ _⟩, F.ne' (by decide) _ _, F.neb _ _⟩
  d12 := by simp [F.ds]
  d12' := by simp [F.ds]
  d1'2 := by simp [F.ds]
  d1'2' := by simp [F.ds]
  d22 := by simpa using F.neb _ _
  mf := F.two (Or.inl (by decide)) cxi cxi
  mf' := F.two (Or.inl (by decide)) cxi cxi
  mg := (siteMU N _).comp _ cwi
  mg' := (siteMU N _).comp _ cwi
  mJ := (siteMU N _).comp _ cji
  mJ' := (siteMU N _).comp _ cji
  pfi := ⟨(F.twoP (Or.inl (by decide)) 1 1).1, (F.twoP (Or.inl (by decide)) 1 1).2.1, (F.twoP (Or.inl (by decide)) 1 1).2.2,
    fun _ _ => F.twoZ (Or.inl (by decide)) (by simp [(cx_ne1 _).symm])⟩
  pfi' := ⟨(F.twoP (Or.inl (by decide)) 1 1).1, (F.twoP (Or.inl (by decide)) 1 1).2.1, (F.twoP (Or.inl (by decide)) 1 1).2.2,
    fun _ _ => F.twoZ (Or.inl (by decide)) (by simp [(cx_ne1 _).symm])⟩
  pgz := ⟨N.e_mem _ _ _, N.e_star _ _ _, by rw [N.e_mul, if_pos rfl], fun _ _ =>
    e_ne (cj_ne3 _).symm⟩
  pgz' := ⟨N.e_mem _ _ _, N.e_star _ _ _, by rw [N.e_mul, if_pos rfl], fun _ _ =>
    e_ne (cj_ne3 _).symm⟩
  r1 := fun u u' => by cases p <;> cases q <;> frame_eval F
  r1i := by cases p <;> cases q <;> frame_eval F
  r2 := fun u v v' => by cases p <;> cases q <;> cases r <;> frame_eval F
  r2J := fun j j' => by cases p <;> cases q <;> cases r <;> frame_eval F
  r2z := by cases p <;> cases q <;> cases r <;> frame_eval F

def cut2 (p q r : Bool) : Cut N h J Y (X × W) where
  R₁ := {F.s 1 q}
  R₁' := {F.s 1 (!q)}
  R₂ := {F.s 0 p} ∪ {F.s 2 r}
  R₂' := {F.s 0 (!p)} ∪ {F.s 2 (!r)}
  f := fun x x' => N.e (F.s 1 q) (cx x) (cx x')
  f' := fun x x' => N.e (F.s 1 (!q)) (cx x) (cx x')
  fi := N.e (F.s 1 q) 1 1
  fi' := N.e (F.s 1 (!q)) 1 1
  g := fun a b => N.e (F.s 0 p) (cx a.1) (cx b.1) * N.e (F.s 2 r) (cw a.2) (cw b.2)
  g' := fun a b => N.e (F.s 0 (!p)) (cx a.1) (cx b.1) * N.e (F.s 2 (!r)) (cw a.2) (cw b.2)
  gJ := fun j j' => N.e (F.s 0 p) 1 1 * N.e (F.s 2 r) (cj j) (cj j')
  gJ' := fun j j' => N.e (F.s 0 (!p)) 1 1 * N.e (F.s 2 (!r)) (cj j) (cj j')
  gz := N.e (F.s 0 p) 1 1 * N.e (F.s 2 r) 3 3
  gz' := N.e (F.s 0 (!p)) 1 1 * N.e (F.s 2 (!r)) 3 3
  d11 := by simpa using F.neb _ _
  d12 := by simp [F.ds]
  d12' := by simp [F.ds]
  d1'2 := by simp [F.ds]
  d1'2' := by simp [F.ds]
  d22 := by
    simp only [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_singleton]
    exact ⟨⟨F.neb _ _, F.ne' (by decide) _ _⟩, F.ne' (by decide) _ _, F.neb _ _⟩
  mf := (siteMU N _).comp _ cxi
  mf' := (siteMU N _).comp _ cxi
  mg := F.two (Or.inl (by decide)) cxi cwi
  mg' := F.two (Or.inl (by decide)) cxi cwi
  mJ := (F.two (C := Unit) (D := J) (Or.inl (by decide)) (c := fun _ => 1) (fun _ _ _ => rfl) cji).comp
    (fun j => ((), j)) (fun _ _ e => (Prod.ext_iff.1 e).2)
  mJ' := (F.two (C := Unit) (D := J) (Or.inl (by decide)) (c := fun _ => 1) (fun _ _ _ => rfl) cji).comp
    (fun j => ((), j)) (fun _ _ e => (Prod.ext_iff.1 e).2)
  pfi := ⟨N.e_mem _ _ _, N.e_star _ _ _, by rw [N.e_mul, if_pos rfl], fun _ _ =>
    e_ne (cx_ne1 _).symm⟩
  pfi' := ⟨N.e_mem _ _ _, N.e_star _ _ _, by rw [N.e_mul, if_pos rfl], fun _ _ =>
    e_ne (cx_ne1 _).symm⟩
  pgz := ⟨(F.twoP (Or.inl (by decide)) 1 3).1, (F.twoP (Or.inl (by decide)) 1 3).2.1, (F.twoP (Or.inl (by decide)) 1 3).2.2,
    fun _ _ => F.twoZ (Or.inl (by decide)) (by simp [(cj_ne3 _).symm])⟩
  pgz' := ⟨(F.twoP (Or.inl (by decide)) 1 3).1, (F.twoP (Or.inl (by decide)) 1 3).2.1, (F.twoP (Or.inl (by decide)) 1 3).2.2,
    fun _ _ => F.twoZ (Or.inl (by decide)) (by simp [(cj_ne3 _).symm])⟩
  r1 := fun u u' => by cases q <;> frame_eval F
  r1i := by cases q <;> frame_eval F
  r2 := fun u v v' => by cases p <;> cases q <;> cases r <;> frame_eval F
  r2J := fun j j' => by cases p <;> cases q <;> cases r <;> frame_eval F
  r2z := by cases p <;> cases q <;> cases r <;> frame_eval F

/-- `X × Y × W ≃ (X × Y) × W`. -/
def e12 (X Y W : Type*) : X × Y × W ≃ (X × Y) × W := (Equiv.prodAssoc X Y W).symm
/-- `X × Y × W ≃ Y × (X × W)`. -/
def e2 (X Y W : Type*) : X × Y × W ≃ Y × (X × W) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Infinite ι] {le : Rel N} (pr : Principles N le) {I : Type*} [Fintype I] [DecidableEq I]
  {C : Matrix J J ℂ} (hC : IsPr C)
include pr hC

theorem switch1 (p q r : Bool) {α : I → Matrix X X ℂ} {lam : I → Matrix (Y × W) (Y × W) ℂ}
    (hα : CtrlFam α) (hl : ∀ i, IsPr (lam i)) :
    Eqv le ((F.pres p q r).ev _ (isPr_blocks (ctl_isPr (Equiv.refl (X × Y × W)) hα hl) hC))
      ((F.pres (!p) q r).ev _
        (isPr_blocks (ctl_isPr (Equiv.refl (X × Y × W)) hα.tr hl) hC)) := by
  refine (F.cut1 p q r).switch pr (Equiv.refl _) (F.pres p q r) (F.pres (!p) q r) rfl rfl
    (fun _ _ _ _ => rfl) (fun _ _ => rfl) rfl (fun _ _ _ _ => rfl) (fun _ _ => rfl) rfl hα hl hC
    (fun _ _ _ _ => by rw [ctl_apply]; rfl) (fun _ _ _ _ => by rw [ctl_apply]; rfl) _ _

theorem switch12 (p q r : Bool) {α : I → Matrix (X × Y) (X × Y) ℂ} {lam : I → Matrix W W ℂ}
    (hα : CtrlFam α) (hl : ∀ i, IsPr (lam i)) :
    Eqv le ((F.pres p q r).ev _ (isPr_blocks (ctl_isPr (e12 X Y W) hα hl) hC))
      ((F.pres (!p) (!q) r).ev _ (isPr_blocks (ctl_isPr (e12 X Y W) hα.tr hl) hC)) := by
  refine (F.cut12 p q r).switch pr (e12 X Y W) (F.pres p q r) (F.pres (!p) (!q) r)
    (Finset.union_assoc _ _ _).symm (Finset.union_assoc _ _ _).symm
    (fun _ _ _ _ => (mul_assoc _ _ _).symm) (fun _ _ => (mul_assoc _ _ _).symm)
    (mul_assoc _ _ _).symm (fun _ _ _ _ => (mul_assoc _ _ _).symm)
    (fun _ _ => (mul_assoc _ _ _).symm) (mul_assoc _ _ _).symm hα hl hC
    (fun _ _ _ _ => by rw [ctl_apply]; rfl) (fun _ _ _ _ => by rw [ctl_apply]; rfl) _ _

theorem switch2 (p q r : Bool) {α : I → Matrix Y Y ℂ} {lam : I → Matrix (X × W) (X × W) ℂ}
    (hα : CtrlFam α) (hl : ∀ i, IsPr (lam i)) :
    Eqv le ((F.pres p q r).ev _ (isPr_blocks (ctl_isPr (e2 X Y W) hα hl) hC))
      ((F.pres p (!q) r).ev _ (isPr_blocks (ctl_isPr (e2 X Y W) hα.tr hl) hC)) := by
  have sw : ∀ (b : Bool) (m n m' n' m'' n'' : ℕ),
      N.e (F.s 0 p) m n * (N.e (F.s 1 b) m' n' * N.e (F.s 2 r) m'' n'') =
      N.e (F.s 1 b) m' n' * (N.e (F.s 0 p) m n * N.e (F.s 2 r) m'' n'') :=
    fun b m n m' n' m'' n'' => by
      rw [← mul_assoc, F.cmo (Or.inl (by decide)), mul_assoc]
  refine (F.cut2 p q r).switch pr (e2 X Y W) (F.pres p q r) (F.pres p (!q) r)
    (Finset.union_left_comm _ _ _) (Finset.union_left_comm _ _ _)
    (fun _ _ _ _ => sw _ _ _ _ _ _ _) (fun _ _ => sw _ _ _ _ _ _ _) (sw _ _ _ _ _ _ _)
    (fun _ _ _ _ => sw _ _ _ _ _ _ _) (fun _ _ => sw _ _ _ _ _ _ _) (sw _ _ _ _ _ _ _) hα hl hC
    (fun _ _ _ _ => by rw [ctl_apply]; rfl) (fun _ _ _ _ => by rw [ctl_apply]; rfl) _ _
end Frame

end EverettianProbability.OrdinalBorn
