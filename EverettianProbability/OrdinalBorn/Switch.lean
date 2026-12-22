import EverettianProbability.OrdinalBorn.Load
import Mathlib.Data.Matrix.Block

/-!
**FR.** Version matricielle du changement de partage, avec bloc inactif et
partie commune extérieure : transposer partiellement le facteur de contrôle
d'une projection contrôlée ne change pas son rang.

**EN.** Matrix form of the control switch, with an inert block and an outside
common part: partially transposing the control factor of a controlled projection
does not change its rank.
-/

set_option linter.unusedSectionVars false

noncomputable section

open scoped InnerProductSpace
open Matrix

namespace EverettianProbability.OrdinalBorn

variable {ι H : Type*} [DecidableEq ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N : RegisterNet ι H}

/-- **FR.** Famille de contrôle : projections matricielles orthogonales.
**EN.** Control family: orthogonal matrix projections. -/
structure CtrlFam {I U : Type*} [DecidableEq I] [Fintype U] (α : I → Matrix U U ℂ) : Prop where
  sa : ∀ i, (α i)ᴴ = α i
  mul : ∀ i j, α i * α j = if i = j then α i else 0

variable {Ka J Ua Va I : Type*} [Fintype Ka] [DecidableEq Ka] [Fintype J] [DecidableEq J]
  [Fintype Ua] [DecidableEq Ua] [Fintype Va] [DecidableEq Va] [Fintype I] [DecidableEq I]

theorem op_blocks {A : Ka ⊕ J → Ka ⊕ J → H →L[ℂ] H} (P : Matrix Ka Ka ℂ) (C : Matrix J J ℂ) :
    op A (fromBlocks P 0 0 C) = op (fun k l => A (Sum.inl k) (Sum.inl l)) P +
      op (fun k l => A (Sum.inr k) (Sum.inr l)) C := by
  simp only [op, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_smul,
    Finset.sum_const_zero, add_zero, zero_add]

theorem op_prod (f : Ua → Ua → H →L[ℂ] H) (g : Va → Va → H →L[ℂ] H) (A : Matrix Ua Ua ℂ)
    (B : Matrix Va Va ℂ) : op f A * op g B =
      ∑ u, ∑ u', ∑ v, ∑ v', (A u u' * B v v') • (f u u' * g v v') := by
  rw [op, op, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v' _ => smul_mul_smul_comm _ _ _ _

theorem op_ctrl (e : Ka ≃ Ua × Va) {A : Ka → Ka → H →L[ℂ] H} {f : Ua → Ua → H →L[ℂ] H}
    {g : Va → Va → H →L[ℂ] H} (hA : ∀ u v u' v', A (e.symm (u, v)) (e.symm (u', v')) =
      f u u' * g v v') {α : I → Matrix Ua Ua ℂ} {lam : I → Matrix Va Va ℂ} {P : Matrix Ka Ka ℂ}
    (hP : ∀ u v u' v', P (e.symm (u, v)) (e.symm (u', v')) = ∑ i, α i u u' * lam i v v') :
    op A P = ∑ i, op f (α i) * op g (lam i) := by
  have : op A P = ∑ p : Ua × Va, ∑ q : Ua × Va, P (e.symm p) (e.symm q) •
      A (e.symm p) (e.symm q) := by
    simp only [op]
    rw [← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun p _ => (e.symm.sum_comp _).symm
  rw [this]
  simp only [Fintype.sum_prod_type, hA, hP, Finset.sum_smul, op_prod]
  calc ∑ u, ∑ v, ∑ u', ∑ v', ∑ i, (α i u u' * lam i v v') • (f u u' * g v v')
      = ∑ u, ∑ u', ∑ v, ∑ v', ∑ i, (α i u u' * lam i v v') • (f u u' * g v v') :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ u, ∑ u', ∑ v, ∑ i, ∑ v', (α i u u' * lam i v v') • (f u u' * g v v') :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ =>
          Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = ∑ u, ∑ u', ∑ i, ∑ v, ∑ v', (α i u u' * lam i v v') • (f u u' * g v v') :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => Finset.sum_comm
    _ = ∑ u, ∑ i, ∑ u', ∑ v, ∑ v', (α i u u' * lam i v v') • (f u u' * g v v') :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ i, ∑ u, ∑ u', ∑ v, ∑ v', (α i u u' * lam i v v') • (f u u' * g v v') :=
        Finset.sum_comm

/-- **FR.** Données d'un partage à deux registres. **EN.** Data of a two-register cut. -/
structure Cut (N : RegisterNet ι H) (h : Hist N) (J Ua Va : Type*) [DecidableEq J]
    [DecidableEq Ua] [DecidableEq Va] where
  R₁ : Finset ι
  R₁' : Finset ι
  R₂ : Finset ι
  R₂' : Finset ι
  f : Ua → Ua → H →L[ℂ] H
  f' : Ua → Ua → H →L[ℂ] H
  fi : H →L[ℂ] H
  fi' : H →L[ℂ] H
  g : Va → Va → H →L[ℂ] H
  g' : Va → Va → H →L[ℂ] H
  gJ : J → J → H →L[ℂ] H
  gJ' : J → J → H →L[ℂ] H
  gz : H →L[ℂ] H
  gz' : H →L[ℂ] H
  d11 : Disjoint R₁ R₁'
  d12 : Disjoint R₁ R₂
  d12' : Disjoint R₁ R₂'
  d1'2 : Disjoint R₁' R₂
  d1'2' : Disjoint R₁' R₂'
  d22 : Disjoint R₂ R₂'
  mf : MU N R₁ f
  mf' : MU N R₁' f'
  mg : MU N R₂ g
  mg' : MU N R₂' g'
  mJ : MU N R₂ gJ
  mJ' : MU N R₂' gJ'
  pfi : fi ∈ N.loc R₁ ∧ star fi = fi ∧ fi * fi = fi ∧ ∀ u v, fi * f u v = 0
  pfi' : fi' ∈ N.loc R₁' ∧ star fi' = fi' ∧ fi' * fi' = fi' ∧ ∀ u v, fi' * f' u v = 0
  pgz : gz ∈ N.loc R₂ ∧ star gz = gz ∧ gz * gz = gz ∧ ∀ u v, gz * gJ u v = 0
  pgz' : gz' ∈ N.loc R₂' ∧ star gz' = gz' ∧ gz' * gz' = gz' ∧ ∀ u v, gz' * gJ' u v = 0
  r1 : ∀ u u', f u u' (state N h) = f' u' u (state N h)
  r1i : fi (state N h) = fi' (state N h)
  r2 : ∀ u v v', f u u (g v v' (state N h)) = f u u (g' v' v (state N h))
  r2J : ∀ j j', fi (gJ j j' (state N h)) = fi (gJ' j' j (state N h))
  r2z : fi (gz (state N h)) = fi (gz' (state N h))

private theorem fam_aux {S : Finset ι} {f : Ua → Ua → H →L[ℂ] H} (mf : MU N S f)
    {fi : H →L[ℂ] H} (p : fi ∈ N.loc S ∧ star fi = fi ∧ fi * fi = fi ∧ ∀ u v, fi * f u v = 0)
    {α : I → Matrix Ua Ua ℂ} (hα : CtrlFam α) :
    ProjFam N (Option I) S (fun i => i.elim fi (fun i => op f (α i))) := by
  obtain ⟨p1, p2, p3, p4⟩ := p
  have z1 : ∀ M, fi * op f M = 0 := fun M => by
    simp only [op, Finset.mul_sum, mul_smul_comm, p4, smul_zero, Finset.sum_const_zero]
  have z2 : ∀ i, op f (α i) * fi = 0 := fun i => by
    have := congrArg star (z1 (α i))
    rwa [star_mul, op_star mf, hα.sa, p2, star_zero] at this
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | i); exacts [p1, op_mem mf _]
  · rintro (_ | i)
    · exact p2
    · change star (op f (α i)) = _; rw [op_star mf, hα.sa]; rfl
  · rintro (_ | i) (_ | j)
    · simpa using p3
    · simpa using z1 _
    · simpa using z2 _
    · change op f (α i) * op f (α j) = _
      rw [op_mul mf, hα.mul]; simp only [Option.some.injEq]
      split_ifs
      · rfl
      · simp [op]

private theorem tgt_aux {S : Finset ι} {g : Va → Va → H →L[ℂ] H} (mg : MU N S g)
    {gJ : J → J → H →L[ℂ] H} (mJ : MU N S gJ) {gz : H →L[ℂ] H}
    (p : gz ∈ N.loc S ∧ star gz = gz ∧ gz * gz = gz ∧ ∀ u v, gz * gJ u v = 0)
    {lam : I → Matrix Va Va ℂ} (hl : ∀ i, IsPr (lam i)) {C : Matrix J J ℂ} (hC : IsPr C) :
    Targets N (Option I) S (fun i => i.elim (op gJ C + gz) (fun i => op g (lam i))) := by
  obtain ⟨p1, p2, p3, p4⟩ := p
  have z1 : gz * op gJ C = 0 := by
    simp only [op, Finset.mul_sum, mul_smul_comm, p4, smul_zero, Finset.sum_const_zero]
  have z2 : op gJ C * gz = 0 := by
    have := congrArg star z1
    rwa [star_mul, op_star mJ, hC.1, p2, star_zero] at this
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | i); exacts [add_mem (op_mem mJ _) p1, op_mem mg _]
  · rintro (_ | i)
    · change star (op gJ C + gz) = op gJ C + gz; rw [star_add, op_star mJ, hC.1, p2]
    · change star (op g (lam i)) = op g (lam i); rw [op_star mg, (hl i).1]
  · rintro (_ | i)
    · change (op gJ C + gz) * (op gJ C + gz) = op gJ C + gz
      rw [add_mul, mul_add, mul_add, op_mul mJ, hC.2, z1, z2, p3, add_zero, zero_add]
    · change op g (lam i) * op g (lam i) = op g (lam i); rw [op_mul mg, (hl i).2]

theorem CtrlFam.tr {α : I → Matrix Ua Ua ℂ} (h : CtrlFam α) : CtrlFam (fun i => (α i)ᵀ) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · rw [cT_comm, h.sa]
  · rw [← transpose_mul, h.mul]
    by_cases e : i = j
    · subst e; simp
    · rw [if_neg (Ne.symm e), if_neg e, transpose_zero]

variable [Infinite ι]

/-- **FR.** Changement de partage, forme matricielle. **EN.** Control switch, matrix form. -/
theorem Cut.switch {le : Rel N} (pr : Principles N le) {h : Hist N} (c : Cut N h J Ua Va)
    (e : Ka ≃ Ua × Va) (π ρ : Pres N h (Ka ⊕ J)) (hS : π.S = c.R₁ ∪ c.R₂) (hS' : ρ.S = c.R₁' ∪ c.R₂)
    (hA : ∀ u v u' v', π.A (Sum.inl (e.symm (u, v))) (Sum.inl (e.symm (u', v'))) =
      c.f u u' * c.g v v')
    (hAJ : ∀ j j', π.A (Sum.inr j) (Sum.inr j') = c.fi * c.gJ j j') (hZ : π.Z = c.fi * c.gz)
    (hA' : ∀ u v u' v', ρ.A (Sum.inl (e.symm (u, v))) (Sum.inl (e.symm (u', v'))) =
      c.f' u u' * c.g v v')
    (hAJ' : ∀ j j', ρ.A (Sum.inr j) (Sum.inr j') = c.fi' * c.gJ j j') (hZ' : ρ.Z = c.fi' * c.gz)
    {α : I → Matrix Ua Ua ℂ} {lam : I → Matrix Va Va ℂ} (hα : CtrlFam α)
    (hl : ∀ i, IsPr (lam i)) {P Q : Matrix Ka Ka ℂ} {C : Matrix J J ℂ} (hC : IsPr C)
    (hP : ∀ u v u' v', P (e.symm (u, v)) (e.symm (u', v')) = ∑ i, α i u u' * lam i v v')
    (hQ : ∀ u v u' v', Q (e.symm (u, v)) (e.symm (u', v')) = ∑ i, α i u' u * lam i v v')
    (pP : IsPr (fromBlocks P 0 0 C)) (pQ : IsPr (fromBlocks Q 0 0 C)) :
    Eqv le (π.ev _ pP) (ρ.ev _ pQ) := by
  set Ψ := state N h with hΨ
  have opJ : ∀ (F : H →L[ℂ] H) (G : J → J → H →L[ℂ] H), op (fun j j' => F * G j j') C =
      F * op G C := fun F G => by
    simp only [op, Finset.mul_sum, mul_smul_comm]
  have Cfg : ∀ u u' v v', c.g v v' * c.f u u' = c.f u u' * c.g v v' := fun u u' v v' =>
    (N.comm c.d12 (c.mf.mem _ _) (c.mg.mem _ _)).symm
  have Cfg' : ∀ u u' v v', c.g' v v' * c.f u u' = c.f u u' * c.g' v v' := fun u u' v v' =>
    (N.comm c.d12' (c.mf.mem _ _) (c.mg'.mem _ _)).symm
  refine control_switch pr (fam_aux c.mf c.pfi hα) (fam_aux c.mf' c.pfi' hα.tr)
    (tgt_aux c.mg c.mJ c.pgz hl hC) (tgt_aux c.mg' c.mJ' c.pgz' (fun i => (hl i).transpose)
      hC.transpose) c.d11 c.d12 c.d12' c.d1'2 c.d1'2' c.d22 ?_ ?_ _ _ hS ?_ hS' ?_
  · rintro (_ | i)
    · exact c.r1i
    · change op c.f (α i) Ψ = op c.f' (α i)ᵀ Ψ
      rw [op_apply, op_apply, Finset.sum_comm]
      simp only [hΨ, c.r1, Matrix.transpose_apply]
  · rintro (_ | i)
    · change (op c.gJ C + c.gz) (c.fi Ψ) = (op c.gJ' Cᵀ + c.gz') (c.fi Ψ)
      have k1 := N.comm c.d12 c.pfi.1 (add_mem (op_mem c.mJ C) c.pgz.1)
      have k2 := N.comm c.d12' c.pfi.1 (add_mem (op_mem c.mJ' Cᵀ) c.pgz'.1)
      rw [← comm_apply k1, ← comm_apply k2]
      simp only [_root_.add_apply, map_add]
      congr 1
      · rw [op_apply, op_apply, Finset.sum_comm]
        simp only [map_sum, map_smul, hΨ, c.r2J, Matrix.transpose_apply]
      · exact c.r2z
    · change op c.g (lam i) (op c.f (α i) Ψ) = op c.g' (lam i)ᵀ (op c.f (α i) Ψ)
      have key : ∀ u u' v v', c.g v v' (c.f u u' Ψ) = c.g' v' v (c.f u u' Ψ) := fun u u' v v' => by
        rw [comm_apply (Cfg _ _ _ _), comm_apply (Cfg' _ _ _ _)]
        have s : ∀ w, c.f u u' w = c.f u u' (c.f u' u' w) := fun w => by
          rw [c.mf.app, if_pos rfl]
        rw [s, c.r2, ← s]
      rw [op_apply, op_apply (A := c.g'), Finset.sum_comm]
      refine Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun v _ => ?_
      rw [Matrix.transpose_apply]; congr 1
      simp only [op_apply, map_sum, map_smul, key]
  · change op π.A (fromBlocks P 0 0 C) + π.Z = _
    rw [op_blocks, op_ctrl e hA hP, Fintype.sum_option]
    simp only [hAJ, hZ, opJ]
    change _ = c.fi * (op c.gJ C + c.gz) + ∑ i, op c.f (α i) * op c.g (lam i)
    rw [mul_add]; abel
  · change op ρ.A (fromBlocks Q 0 0 C) + ρ.Z = _
    rw [op_blocks, op_ctrl e hA' (α := fun i => (α i)ᵀ) hQ, Fintype.sum_option]
    simp only [hAJ', hZ', opJ]
    change _ = c.fi' * (op c.gJ C + c.gz) + ∑ i, op c.f' (α i)ᵀ * op c.g (lam i)
    rw [mul_add]; abel

end EverettianProbability.OrdinalBorn
