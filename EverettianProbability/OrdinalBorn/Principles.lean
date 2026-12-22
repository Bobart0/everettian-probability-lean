import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
**FR.** Cadre du théorème ordinal : réseau de registres locaux, histoires finies
de portes unitaires, événements copiables, et les quatre principes T, C, L, D.
Aucune additivité, continuité, représentation réelle ni équivalence des poids
égaux n'est supposée. Les quatre principes sont des prémisses.

**EN.** Setting of the ordinal theorem: a net of local registers, finite
histories of unitary gates, copyable events, and the four principles T, C, L, D.
No additivity, continuity, real representation or equal-weight equivalence is
assumed. The four principles are premises.
-/

set_option linter.unusedSectionVars false

noncomputable section

open scoped InnerProductSpace

namespace EverettianProbability.OrdinalBorn

variable {ι H : Type*} [DecidableEq ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **FR.** Réseau de registres : algèbres locales qui commutent sur des régions
disjointes, unités matricielles de chaque site, vecteur initial vierge, et
opérateurs de rang un de chaque région.
**EN.** Register net: local algebras commuting on disjoint regions, matrix units
at each site, a blank initial vector, and the rank-one operators of each region. -/
structure RegisterNet (ι H : Type*) [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  loc : Finset ι → StarSubalgebra ℂ (H →L[ℂ] H)
  mono : ∀ {S T}, S ⊆ T → loc S ≤ loc T
  comm : ∀ {S T}, Disjoint S T → ∀ {a b}, a ∈ loc S → b ∈ loc T → a * b = b * a
  e : ι → ℕ → ℕ → (H →L[ℂ] H)
  e_mem : ∀ i k l, e i k l ∈ loc {i}
  e_mul : ∀ i k l m n, e i k l * e i m n = if l = m then e i k n else 0
  e_star : ∀ i k l, star (e i k l) = e i l k
  Ω : H
  Ω_norm : ‖Ω‖ = 1
  blank : ∀ i, e i 0 0 Ω = Ω
  kb : Finset ι → H → H → (H →L[ℂ] H)
  kb_mem : ∀ R x y, kb R x y ∈ loc R
  kb_star : ∀ R x y, star (kb R x y) = kb R y x
  kb_mul : ∀ R x y z w, (∀ i ∉ R, e i 0 0 y = y) → (∀ i ∉ R, e i 0 0 z = z) →
    kb R x y * kb R z w = ⟪y, z⟫_ℂ • kb R x w
  kb_apply : ∀ R x y z, (∀ i ∉ R, e i 0 0 x = x) → (∀ i ∉ R, e i 0 0 y = y) →
    (∀ i ∉ R, e i 0 0 z = z) → kb R x y z = ⟪y, z⟫_ℂ • x

/-- **FR.** Porte unitaire locale. **EN.** Local unitary gate. -/
structure Gate (N : RegisterNet ι H) where
  S : Finset ι
  U : H →L[ℂ] H
  mem : U ∈ N.loc S
  left : star U * U = 1
  right : U * star U = 1

/-- **FR.** Histoire : suite finie de portes. **EN.** History: finite list of gates. -/
abbrev Hist (N : RegisterNet ι H) := List (Gate N)

/-- **FR.** État produit par une histoire. **EN.** State produced by a history. -/
def state (N : RegisterNet ι H) : Hist N → H
  | [] => N.Ω
  | g :: h => g.U (state N h)

/-- **FR.** Sites touchés. **EN.** Touched sites. -/
def sup (N : RegisterNet ι H) : Hist N → Finset ι
  | [] => ∅
  | g :: h => g.S ∪ sup N h

theorem blank_state (N : RegisterNet ι H) (h : Hist N) {i : ι} (hi : i ∉ sup N h) :
    N.e i 0 0 (state N h) = state N h := by
  induction h with
  | nil => exact N.blank i
  | cons g h ih =>
    simp only [sup, Finset.mem_union, not_or] at hi
    have hc := N.comm (S := {i}) (T := g.S) (by simpa using hi.1) (N.e_mem i 0 0) g.mem
    have := congrArg (fun A : H →L[ℂ] H => A (state N h)) hc
    simp only [mul_apply_eq_comp] at this
    simp only [state, this, ih hi.2]

/-- **FR.** Événement copiable à l'histoire `h`.
**EN.** Copyable event at history `h`. -/
structure Ev (N : RegisterNet ι H) (h : Hist N) where
  S : Finset ι
  P : H →L[ℂ] H
  mem : P ∈ N.loc S
  sa : star P = P
  idem : P * P = P
  copy : ∃ T Q, Disjoint S T ∧ Q ∈ N.loc T ∧ star Q = Q ∧ Q * Q = Q ∧
    Q (state N h) = P (state N h)

/-- **FR.** Relation binaire entre événements, histoires comprises.
**EN.** Binary relation between events, histories included. -/
abbrev Rel (N : RegisterNet ι H) := ∀ {h h' : Hist N}, Ev N h → Ev N h' → Prop

/-- **FR.** PREMISE. Les quatre principes : transitivité, corrélation, localité, dominance.
**EN.** PREMISE. The four principles: transitivity, correlation, locality, dominance. -/
structure Principles (N : RegisterNet ι H) (le : Rel N) : Prop where
  trans : ∀ {h₁ h₂ h₃} (E : Ev N h₁) (F : Ev N h₂) (G : Ev N h₃), le E F → le F G → le E G
  corr : ∀ {h} (E F : Ev N h), Disjoint E.S F.S →
    E.P (state N h) = F.P (state N h) → le E F
  loc_fwd : ∀ {h} (g : Gate N) (E : Ev N h) (F : Ev N (g :: h)), F.S = E.S → F.P = E.P →
    Disjoint g.S E.S → le E F
  loc_bwd : ∀ {h} (g : Gate N) (E : Ev N h) (F : Ev N (g :: h)), F.S = E.S → F.P = E.P →
    Disjoint g.S E.S → le F E
  dom : ∀ {h} (E F : Ev N h), E.S = F.S → F.P * E.P = E.P →
    (F.P - E.P) (state N h) ≠ 0 → le E F ∧ ¬ le F E

section Order
variable {N : RegisterNet ι H} {le : Rel N}

def Eqv (le : Rel N) {h h'} (E : Ev N h) (F : Ev N h') : Prop := le E F ∧ le F E
def Lt (le : Rel N) {h h'} (E : Ev N h) (F : Ev N h') : Prop := le E F ∧ ¬ le F E

variable (pr : Principles N le) {h₁ h₂ h₃ : Hist N}
  {E : Ev N h₁} {F : Ev N h₂} {G : Ev N h₃}
include pr

theorem Eqv.symm' (a : Eqv le E F) : Eqv le F E := ⟨a.2, a.1⟩
theorem Eqv.trans' (a : Eqv le E F) (b : Eqv le F G) : Eqv le E G :=
  ⟨pr.trans _ _ _ a.1 b.1, pr.trans _ _ _ b.2 a.2⟩
theorem Lt.trans' (a : Lt le E F) (b : Lt le F G) : Lt le E G :=
  ⟨pr.trans _ _ _ a.1 b.1, fun c => a.2 (pr.trans _ _ _ b.1 c)⟩
theorem Eqv.lt (a : Eqv le E F) (b : Lt le F G) : Lt le E G :=
  ⟨pr.trans _ _ _ a.1 b.1, fun c => b.2 (pr.trans _ _ _ c a.1)⟩
theorem Lt.eqv (a : Lt le E F) (b : Eqv le F G) : Lt le E G :=
  ⟨pr.trans _ _ _ a.1 b.1, fun c => a.2 (pr.trans _ _ _ b.1 c)⟩

theorem corr_eqv {h : Hist N} (E F : Ev N h) (d : Disjoint E.S F.S)
    (c : E.P (state N h) = F.P (state N h)) : Eqv le E F :=
  ⟨pr.corr E F d c, pr.corr F E d.symm c.symm⟩

/-- **FR.** Réflexivité, par la copie. **EN.** Reflexivity, through the copy. -/
theorem corr_refl {h : Hist N} (E : Ev N h) : Eqv le E E := by
  obtain ⟨T, Q, hd, hQ, hs, hi, hc⟩ := E.copy
  let F : Ev N h := ⟨T, Q, hQ, hs, hi, E.S, E.P, hd.symm, E.mem, E.sa, E.idem, hc.symm⟩
  have a := corr_eqv pr E F hd hc.symm
  exact a.trans' pr (a.symm' pr)
end Order

/-- **FR.** Prolonger un événement par une porte sur son complément et celui de sa copie.
**EN.** Extend an event by a gate off its region. -/
def Ev.extend {N : RegisterNet ι H} {h : Hist N} (g : Gate N) (E : Ev N h)
    (d : Disjoint g.S E.S) : Ev N (g :: h) where
  S := E.S
  P := E.P
  mem := E.mem
  sa := E.sa
  idem := E.idem
  copy := by
    obtain ⟨T, Q, hd, hQ, hs, hi, hc⟩ := E.copy
    refine ⟨T ∪ g.S, g.U * Q * star g.U, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_union_right.2 ⟨hd, d.symm⟩
    · have h1 := N.mono (Finset.subset_union_right (s₁ := T) (s₂ := g.S)) g.mem
      have h2 := N.mono (Finset.subset_union_left (s₁ := T) (s₂ := g.S)) hQ
      exact mul_mem (mul_mem h1 h2) (star_mem h1)
    · simp only [star_mul, star_star, hs, mul_assoc]
    · calc g.U * Q * star g.U * (g.U * Q * star g.U)
          = g.U * Q * (star g.U * g.U) * Q * star g.U := by noncomm_ring
        _ = g.U * (Q * Q) * star g.U := by rw [g.left]; noncomm_ring
        _ = _ := by rw [hi]
    · have hU := N.comm d g.mem E.mem
      have e1 : (g.U * Q * star g.U) (g.U (state N h)) = g.U (Q (state N h)) := by
        have : g.U * Q * star g.U * g.U = g.U * Q := by rw [mul_assoc, g.left, mul_one]
        simpa only [mul_apply_eq_comp] using
          congrArg (fun A : H →L[ℂ] H => A (state N h)) this
      have e2 := congrArg (fun A : H →L[ℂ] H => A (state N h)) hU
      simp only [mul_apply_eq_comp] at e2
      simp only [state, e1, hc, e2]

theorem extend_eqv {N : RegisterNet ι H} {le : Rel N} (pr : Principles N le) {h : Hist N}
    (g : Gate N) (E : Ev N h) (d : Disjoint g.S E.S) : Eqv le E (E.extend g d) :=
  ⟨pr.loc_fwd g E _ rfl rfl d, pr.loc_bwd g E _ rfl rfl d⟩

end EverettianProbability.OrdinalBorn
