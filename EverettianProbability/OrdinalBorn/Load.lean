import EverettianProbability.OrdinalBorn.Presentation

/-!
**FR.** Chargement d'une présentation dans des registres vierges : une porte
locale au côté partenaire y écrit l'indice, sans changer le rang des événements
de l'autre côté.

**EN.** Loading a presentation into blank registers: a gate local to the partner
side writes the index there, without changing the rank of events on the other side.
-/

set_option linter.unusedSectionVars false

noncomputable section

open scoped InnerProductSpace
open Matrix

namespace EverettianProbability.OrdinalBorn

variable {ι H : Type*} [DecidableEq ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N : RegisterNet ι H}
variable {K : Type*} [Fintype K] [DecidableEq K]

theorem MU.app {C : Type*} [DecidableEq C] {S : Finset ι} {A : C → C → H →L[ℂ] H}
    (hA : MU N S A) (k l m n : C) (v : H) :
    A k l (A m n v) = if l = m then A k n v else 0 := by
  rw [mul_app (hA.mul k l m n)]; split_ifs <;> simp

theorem MU.kill {C : Type*} [DecidableEq C] {S : Finset ι} {A : C → C → H →L[ℂ] H}
    (hA : MU N S A) {c₀ : C} {v : H} (hv : A c₀ c₀ v = v) (k : C) {l : C} (hl : l ≠ c₀) :
    A k l v = 0 := by
  rw [← hv, hA.app, if_neg hl]

/-- Unitary gates are injective on vectors. -/
theorem Gate.ne_zero (g : Gate N) {v : H} (hv : v ≠ 0) : g.U v ≠ 0 := by
  intro h0
  apply hv
  have := mul_app g.left v
  rwa [h0, map_zero, eq_comm, one_apply_eq_self] at this

/-- **FR.** Résultat d'un chargement. **EN.** Outcome of a loading step. -/
structure Loaded {h : Hist N} (π : Pres N h K) (k₀ : K) {C : Type*} [DecidableEq C]
    (R : Finset ι) (U : C → C → H →L[ℂ] H) (c₀ : C) (c : Option K → C) where
  g : Gate N
  gS : g.S = π.S' ∪ R
  π' : Pres N (g :: h) K
  eS : π'.S = π.S
  eA : π'.A = π.A
  eZ : π'.Z = π.Z
  eS' : π'.S' = R
  eB : π'.B = fun k l => U (c (some k)) (c (some l))
  eZ' : π'.Z' = U (c none) (c none)
  move : ∀ k l, g.U (π.B l k (state N h)) = U (c (some l)) c₀ (π.B k₀ k (state N h))
  moveZ : g.U (π.Z' (state N h)) = U (c none) c₀ (π.Z' (state N h))
  eq : state N (g :: h) = ∑ k, U (c (some k)) c₀ (π.B k₀ k (state N h)) +
    U (c none) c₀ (π.Z' (state N h)) +
    (state N h - (∑ k, π.B k k (state N h) + π.Z' (state N h)))

theorem load {h : Hist N} (π : Pres N h K) (k₀ : K) {C : Type*} [DecidableEq C]
    {R : Finset ι} {U : C → C → H →L[ℂ] H} (hU : MU N R U) (c₀ : C) (c : Option K → C)
    (hc : Function.Injective c) (hc0 : ∀ n, c n ≠ c₀) (dS : Disjoint R π.S)
    (dS' : Disjoint R π.S') (hb : U c₀ c₀ (state N h) = state N h) :
    Nonempty (Loaded π k₀ R U c₀ c) := by
  set Ψ := state N h with hΨ
  let M : Option K → H →L[ℂ] H := fun n => n.elim π.Z' (fun k => π.B k₀ k)
  let D : Option K → H →L[ℂ] H := fun n => n.elim π.Z' (fun k => π.B k k)
  have Mm : ∀ n, M n ∈ N.loc π.S' := by
    rintro (_ | k); exacts [π.Zm', π.mB.mem _ _]
  have Dm : ∀ n, D n ∈ N.loc π.S' := by
    rintro (_ | k); exacts [π.Zm', π.mB.mem _ _]
  have cU : ∀ (X : H →L[ℂ] H), X ∈ N.loc π.S' → ∀ a b, X * U a b = U a b * X := fun X hX a b =>
    N.comm dS'.symm hX (hU.mem a b)
  have sMM : ∀ n, star (M n) * M n = D n := by
    rintro (_ | k)
    · change star π.Z' * π.Z' = π.Z'; rw [π.Zs', π.Zi']
    · change star (π.B k₀ k) * π.B k₀ k = π.B k k; rw [π.mB.st, π.mB.mul, if_pos rfl]
  have MD : ∀ n m, M n * D m = if n = m then M n else 0 := by
    rintro (_ | k) (_ | l)
    · change π.Z' * π.Z' = _; rw [π.Zi', if_pos rfl]; rfl
    · change π.Z' * π.B l l = _; rw [π.ZB, if_neg (by simp)]
    · change π.B k₀ k * π.Z' = _; rw [π.BZ, if_neg (by simp)]
    · change π.B k₀ k * π.B l l = _
      rw [π.mB.mul]; simp only [Option.some.injEq]
      split_ifs with e
      · subst e; rfl
      · rfl
  let T : Option K → H →L[ℂ] H := fun n => M n * U (c n) c₀
  have sT : ∀ n, star (T n) = star (M n) * U c₀ (c n) := fun n => by
    simp only [T, star_mul, hU.st]
    exact (cU _ (star_mem (Mm n)) _ _).symm
  have TT : ∀ n m, T n * T m = 0 := fun n m => by
    have : T n * T m = M n * M m * (U (c n) c₀ * U (c m) c₀) := by
      simp only [T]
      calc _ = M n * (U (c n) c₀ * M m) * U (c m) c₀ := by noncomm_ring
        _ = _ := by rw [← cU _ (Mm m)]; noncomm_ring
    rw [this, hU.mul, if_neg (Ne.symm (hc0 m)), mul_zero]
  have sTT : ∀ n m, star (T n) * T m = if n = m then D n * U c₀ c₀ else 0 := fun n m => by
    have : star (T n) * T m = star (M n) * M m * (U c₀ (c n) * U (c m) c₀) := by
      rw [sT]; simp only [T]
      calc _ = star (M n) * (U c₀ (c n) * M m) * U (c m) c₀ := by noncomm_ring
        _ = _ := by rw [← cU _ (Mm m)]; noncomm_ring
    rw [this, hU.mul]; simp only [hc.eq_iff]
    split_ifs with e
    · subst e; rw [sMM]
    · rw [mul_zero]
  have TD : ∀ n m, T n * (D m * U c₀ c₀) = if n = m then T n else 0 := fun n m => by
    have : T n * (D m * U c₀ c₀) = M n * D m * (U (c n) c₀ * U c₀ c₀) := by
      simp only [T]
      calc _ = M n * (U (c n) c₀ * D m) * U c₀ c₀ := by noncomm_ring
        _ = _ := by rw [← cU _ (Dm m)]; noncomm_ring
    rw [this, hU.mul, if_pos rfl, MD]; split_ifs <;> simp [T]
  let t := ∑ n, T n
  have ht1 : t * t = 0 := by
    simp only [t, Finset.sum_mul, Finset.mul_sum, TT, Finset.sum_const_zero]
  have hst : star t * t = ∑ n, D n * U c₀ c₀ := by
    simp only [t, star_sum, Finset.sum_mul, Finset.mul_sum, sTT, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have ht2 : t * star t * t = t := by
    rw [mul_assoc, hst]
    simp only [t, Finset.sum_mul, Finset.mul_sum, TD, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have htm : t ∈ N.loc (π.S' ∪ R) := sum_mem fun n _ =>
    mul_mem (N.mono Finset.subset_union_left (Mm n)) (N.mono Finset.subset_union_right (hU.mem _ _))
  let g : Gate N := swapGate N (π.S' ∪ R) t htm ht1 ht2
  -- vecteurs vierges
  have gen : ∀ n v, D n v = v → U c₀ c₀ v = v → g.U v = U (c n) c₀ (M n v) := fun n v h1 h2 => by
    have a : star t v = 0 := by
      simp only [t, star_sum, sT, _root_.sum_apply, mul_apply_eq_comp]
      exact Finset.sum_eq_zero fun m _ => by rw [hU.kill h2 _ (hc0 m), map_zero]
    have b : t v = T n v := by
      simp only [t, _root_.sum_apply]
      rw [Finset.sum_eq_single n]
      · intro m _ hm
        have := mul_app (TD m n) v
        have hv : (D n * U c₀ c₀) v = v := by rw [mul_apply_eq_comp, h2, h1]
        rw [hv, if_neg hm] at this
        simpa using this
      · intro hn; exact absurd (Finset.mem_univ n) hn
    have d : star t (t v) = v := by
      rw [mul_app hst]
      simp only [_root_.sum_apply, mul_apply_eq_comp, h2]
      rw [Finset.sum_eq_single n, h1]
      · intro m _ hm
        have : D m * D n = 0 := by rw [← sMM m, mul_assoc, MD, if_neg hm, mul_zero]
        rw [← h1, mul_app this]; simp
      · intro hn; exact absurd (Finset.mem_univ n) hn
    rw [show g.U = (swapGate N (π.S' ∪ R) t htm ht1 ht2).U from rfl, swapGate_apply_move a d, b]
    simp only [T, mul_apply_eq_comp]
    exact comm_apply (cU _ (Mm n) _ _) v
  have bl : ∀ X, X ∈ N.loc π.S' → U c₀ c₀ (X Ψ) = X Ψ := fun X hX => by
    rw [← comm_apply (cU X hX _ _), hb]
  have move : ∀ k l, g.U (π.B l k Ψ) = U (c (some l)) c₀ (π.B k₀ k Ψ) := fun k l => by
    rw [gen (some l) (π.B l k Ψ) ?_ (bl _ (π.mB.mem _ _))]
    · change U (c (some l)) c₀ (π.B k₀ l (π.B l k Ψ)) = _
      rw [π.mB.app, if_pos rfl]
    · change π.B l l (π.B l k Ψ) = _; rw [π.mB.app, if_pos rfl]
  have moveZ : g.U (π.Z' Ψ) = U (c none) c₀ (π.Z' Ψ) := by
    rw [gen none (π.Z' Ψ) ?_ (bl _ π.Zm')]
    · change U (c none) c₀ (π.Z' (π.Z' Ψ)) = _; rw [mul_app π.Zi']
    · change π.Z' (π.Z' Ψ) = _; rw [mul_app π.Zi']
  let o := Ψ - (∑ k, π.B k k Ψ + π.Z' Ψ)
  have fixo : g.U o = o := by
    have ob : U c₀ c₀ o = o := by
      simp only [o, map_sub, map_add, map_sum, hb, bl _ (π.mB.mem _ _), bl _ π.Zm']
    have oD : ∀ n, D n o = 0 := by
      rintro (_ | k)
      · change π.Z' o = 0
        simp only [o, map_sub, map_add, map_sum, mul_app π.Zi']
        rw [Finset.sum_eq_zero fun k _ => by rw [mul_app (π.ZB k k)]; simp]; simp
      · change π.B k k o = 0
        simp only [o, map_sub, map_add, map_sum, π.mB.app, Finset.sum_ite_eq, Finset.mem_univ,
          if_true]
        rw [mul_app (π.BZ k k)]; simp
    refine swapGate_apply_fix ?_ ?_
    · simp only [t, star_sum, sT, _root_.sum_apply, mul_apply_eq_comp]
      exact Finset.sum_eq_zero fun m _ => by rw [hU.kill ob _ (hc0 m), map_zero]
    · simp only [t, _root_.sum_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      have := mul_app (TD m m) o
      have hv : (D m * U c₀ c₀) o = 0 := by rw [mul_apply_eq_comp, ob, oD]
      rw [hv, if_pos rfl, map_zero] at this
      exact this.symm
  have eq : state N (g :: h) = ∑ k, U (c (some k)) c₀ (π.B k₀ k Ψ) +
      U (c none) c₀ (π.Z' Ψ) + o := by
    have e1 : Ψ = (∑ k, π.B k k Ψ + π.Z' Ψ) + o := by simp only [o]; abel
    calc g.U Ψ = g.U ((∑ k, π.B k k Ψ + π.Z' Ψ) + o) := by rw [← e1]
      _ = _ := by rw [map_add, map_add, map_sum, fixo, moveZ]; simp only [move]
  have ob : U c₀ c₀ o = o := by
    simp only [o, map_sub, map_add, map_sum, hb, bl _ (π.mB.mem _ _), bl _ π.Zm']
  have dg : Disjoint π.S (π.S' ∪ R) := Finset.disjoint_union_right.2 ⟨π.dis, dS.symm⟩
  have through : ∀ X, X ∈ N.loc π.S → X (state N (g :: h)) = g.U (X Ψ) := fun X hX =>
    comm_apply (N.comm dg hX g.mem) Ψ
  have rd : ∀ a n, U a (c n) (state N (g :: h)) =
      n.elim (U a c₀ (π.Z' Ψ)) (fun k => U a c₀ (π.B k₀ k Ψ)) := fun a n => by
    rw [eq, map_add, map_add, map_sum, hU.kill ob _ (hc0 n), add_zero]
    simp only [hU.app, hc.eq_iff]
    rcases n with _ | k
    · simp
    · simp
  exact ⟨{
    g := g
    gS := rfl
    π' := {
      S := π.S
      S' := R
      A := π.A
      B := fun k l => U (c (some k)) (c (some l))
      Z := π.Z
      Z' := U (c none) (c none)
      dis := dS.symm
      mA := π.mA
      mB := ⟨fun _ _ => hU.mem _ _, fun _ _ => hU.st _ _, fun k l m n => by
        rw [hU.mul]; simp only [hc.eq_iff, Option.some.injEq]⟩
      AB := fun k l => by
        rw [through _ (π.mA.mem _ _), π.AB, move, rd]; rfl
      ne := fun k => by
        rw [through _ (π.mA.mem _ _)]; exact g.ne_zero (π.ne k)
      Zm := π.Zm
      Zs := π.Zs
      Zi := π.Zi
      ZA := π.ZA
      Zm' := hU.mem _ _
      Zs' := hU.st _ _
      Zi' := by rw [hU.mul, if_pos rfl]
      ZB := fun k l => by rw [hU.mul, if_neg (by rw [hc.eq_iff]; simp)]
      ZZ := by rw [through _ π.Zm, π.ZZ, moveZ, rd]; rfl }
    eS := rfl
    eA := rfl
    eZ := rfl
    eS' := rfl
    eB := rfl
    eZ' := rfl
    move := move
    moveZ := moveZ
    eq := eq }⟩

theorem Loaded.eqv {le : Rel N} (pr : Principles N le) {h : Hist N} {π : Pres N h K} {k₀ : K}
    {C : Type*} [DecidableEq C] {R : Finset ι} {U : C → C → H →L[ℂ] H} {c₀ : C}
    {c : Option K → C} (L : Loaded π k₀ R U c₀ c) (dS : Disjoint R π.S)
    {P : Matrix K K ℂ} (hP : IsPr P) : Eqv le (π.ev P hP) (L.π'.ev P hP) := by
  have d : Disjoint L.g.S (π.ev P hP).S := by
    rw [L.gS]; exact Finset.disjoint_union_left.2 ⟨π.dis.symm, dS⟩
  have := extend_eqv pr L.g (π.ev P hP) d
  have e : (π.ev P hP).extend L.g d = L.π'.ev P hP := by
    refine Ev.ext' L.eS.symm ?_
    change op π.A P + π.Z = op L.π'.A P + L.π'.Z
    rw [L.eA, L.eZ]
  rwa [e] at this

end EverettianProbability.OrdinalBorn
