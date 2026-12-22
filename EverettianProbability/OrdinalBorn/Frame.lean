import EverettianProbability.OrdinalBorn.Switch

/-!
**FR.** Cadre à trois paires de registres : toute présentation indexée par
`(X × Y × W) ⊕ J` a les mêmes rangs qu'une présentation portée par trois paires
de registres neufs, dont chaque membre peut être choisi à gauche ou à droite.

**EN.** Three-pair register frame: every presentation indexed by
`(X × Y × W) ⊕ J` has the same ranks as one carried by three fresh pairs of
registers, where the member of each pair can be chosen on either side.
-/

set_option linter.unusedSectionVars false

noncomputable section

open scoped InnerProductSpace
open Matrix

namespace EverettianProbability.OrdinalBorn

variable {ι H : Type*} [DecidableEq ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N : RegisterNet ι H}

theorem siteMU (N : RegisterNet ι H) (i : ι) : MU N {i} (N.e i) :=
  ⟨N.e_mem i, N.e_star i, N.e_mul i⟩

theorem MU.comp {C D : Type*} [DecidableEq C] [DecidableEq D] {S : Finset ι}
    {A : C → C → H →L[ℂ] H} (hA : MU N S A) (c : D → C) (hc : Function.Injective c) :
    MU N S (fun a b => A (c a) (c b)) :=
  ⟨fun _ _ => hA.mem _ _, fun _ _ => hA.st _ _, fun k l m n => by
    rw [hA.mul]; simp only [hc.eq_iff]⟩

theorem MU.prod {C D : Type*} [DecidableEq C] [DecidableEq D] {S T : Finset ι}
    {A : C → C → H →L[ℂ] H} {B : D → D → H →L[ℂ] H} (hA : MU N S A) (hB : MU N T B)
    (d : Disjoint S T) : MU N (S ∪ T) (fun a b : C × D => A a.1 b.1 * B a.2 b.2) where
  mem _ _ := mul_mem (N.mono Finset.subset_union_left (hA.mem _ _))
    (N.mono Finset.subset_union_right (hB.mem _ _))
  st a b := by
    rw [star_mul, hA.st, hB.st]; exact (N.comm d (hA.mem _ _) (hB.mem _ _)).symm
  mul a b a' b' := by
    have : A a.1 b.1 * B a.2 b.2 * (A a'.1 b'.1 * B a'.2 b'.2) =
        A a.1 b.1 * A a'.1 b'.1 * (B a.2 b.2 * B a'.2 b'.2) := by
      calc _ = A a.1 b.1 * (B a.2 b.2 * A a'.1 b'.1) * B a'.2 b'.2 := by noncomm_ring
        _ = _ := by rw [← N.comm d (hA.mem _ _) (hB.mem _ _)]; noncomm_ring
    rw [this, hA.mul, hB.mul]
    simp only [Prod.ext_iff]
    split_ifs <;> simp_all

/-- Three-site matrix units. -/
def U3 (N : RegisterNet ι H) (a b c : ι) (p q : ℕ × ℕ × ℕ) : H →L[ℂ] H :=
  N.e a p.1 q.1 * (N.e b p.2.1 q.2.1 * N.e c p.2.2 q.2.2)

theorem U3_mu (N : RegisterNet ι H) {a b c : ι} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    MU N ({a} ∪ ({b} ∪ {c})) (U3 N a b c) :=
  (siteMU N a).prod ((siteMU N b).prod (siteMU N c) (by simpa using bc))
    (by simp [ab, ac])

section Codes
variable {X Y W J : Type*} [Fintype X] [Fintype Y] [Fintype W] [Fintype J]

def cx {X : Type*} [Fintype X] (x : X) : ℕ := (Fintype.equivFin X x : ℕ) + 2
def cw {W : Type*} [Fintype W] (w : W) : ℕ := 3 * (Fintype.equivFin W w : ℕ) + 1
def cj {J : Type*} [Fintype J] (j : J) : ℕ := 3 * (Fintype.equivFin J j : ℕ) + 2

theorem cx_inj {x x' : X} : cx x = cx x' ↔ x = x' := by
  simp only [cx, add_left_inj, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq]
theorem cw_inj {x x' : X} : cw x = cw x' ↔ x = x' := by
  simp only [cw, add_left_inj, Nat.mul_right_inj (show (3 : ℕ) ≠ 0 by decide), Fin.val_inj,
    EmbeddingLike.apply_eq_iff_eq]
theorem cj_inj {x x' : X} : cj x = cj x' ↔ x = x' := by
  simp only [cj, add_left_inj, Nat.mul_right_inj (show (3 : ℕ) ≠ 0 by decide), Fin.val_inj,
    EmbeddingLike.apply_eq_iff_eq]
theorem cx_ne0 (x : X) : cx x ≠ 0 := by unfold cx; omega
theorem cx_ne1 (x : X) : cx x ≠ 1 := by unfold cx; omega
theorem cw_ne0 (x : X) : cw x ≠ 0 := by unfold cw; omega
theorem cj_ne0 (x : X) : cj x ≠ 0 := by unfold cj; omega
theorem cw_ne3 (x : X) : cw x ≠ 3 := by unfold cw; omega
theorem cj_ne3 (x : X) : cj x ≠ 3 := by unfold cj; omega
theorem cw_ne_cj (x : X) (y : Y) : cw x ≠ cj y := by unfold cw cj; omega

/-- Codes of the indices; `none` is the outside common part. -/
def code : Option ((X × Y × W) ⊕ J) → ℕ × ℕ × ℕ
  | some (Sum.inl (x, y, w)) => (cx x, cx y, cw w)
  | some (Sum.inr j) => (1, 1, cj j)
  | none => (1, 1, 3)

theorem code_inj : Function.Injective (code (X := X) (Y := Y) (W := W) (J := J)) := by
  rintro (_ | ⟨x, y, w⟩ | j) (_ | ⟨x', y', w'⟩ | j') h <;>
    simp only [code, Prod.mk.injEq, cx_inj, cw_inj, cj_inj] at h
  · rfl
  · exact absurd h.1.symm (cx_ne1 _)
  · exact absurd h.2.2.symm (cj_ne3 _)
  · exact absurd h.1 (cx_ne1 _)
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · exact absurd h.1 (cx_ne1 _)
  · exact absurd h.2.2 (cj_ne3 _)
  · exact absurd h.1.symm (cx_ne1 _)
  · rw [h.2.2]

theorem code_ne (n : Option ((X × Y × W) ⊕ J)) : code n ≠ (0, 0, 0) := by
  rcases n with (_ | ⟨x, y, w⟩ | j) <;> simp [code, cx_ne0]
end Codes

variable {X Y W J : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]

/-- Product vector carrying codes `(a,b,c)` on the `true` side, `(a',b',c')` on the other. -/
def TV (N : RegisterNet ι H) (s : Fin 3 → Bool → ι) (a b c a' b' c' : ℕ) (v : H) : H :=
  N.e (s 0 true) a 0 (N.e (s 1 true) b 0 (N.e (s 2 true) c 0
    (N.e (s 0 false) a' 0 (N.e (s 1 false) b' 0 (N.e (s 2 false) c' 0 v)))))

/-- **FR.** Cadre de registres. **EN.** Register frame. -/
structure Frame (N : RegisterNet ι H) (h : Hist N) (X Y W J : Type*) [Fintype X] [Fintype Y]
    [Fintype W] [Fintype J] where
  s : Fin 3 → Bool → ι
  inj : ∀ i b i' b', s i b = s i' b' → i = i' ∧ b = b'
  χ : H
  ζ : H
  o : H
  bχ : ∀ i b, N.e (s i b) 0 0 χ = χ
  bζ : ∀ i b, N.e (s i b) 0 0 ζ = ζ
  bo : ∀ i b, N.e (s i b) 0 0 o = o
  χ0 : χ ≠ 0
  eq : state N h = (∑ x : X, ∑ y : Y, ∑ w : W, TV N s (cx x) (cx y) (cw w) (cx x) (cx y) (cw w) χ) +
    (∑ j : J, TV N s 1 1 (cj j) 1 1 (cj j) χ) + TV N s 1 1 3 1 1 3 ζ + o

namespace Frame
variable {h : Hist N} (F : Frame N h X Y W J)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq W] [DecidableEq J] in
theorem cm {i i' : Fin 3} {b b' : Bool} (d : i ≠ i' ∨ b ≠ b') (m n p q : ℕ) (v : H) :
    N.e (F.s i b) m n (N.e (F.s i' b') p q v) = N.e (F.s i' b') p q (N.e (F.s i b) m n v) :=
  comm_apply (N.comm (by
    rw [Finset.disjoint_singleton]
    intro e
    obtain ⟨rfl, rfl⟩ := F.inj _ _ _ _ e
    simp at d) (N.e_mem _ _ _) (N.e_mem _ _ _)) v

section Act
variable (a b c a' b' c' m n : ℕ) (v : H)
omit [DecidableEq X] [DecidableEq Y] [DecidableEq W] [DecidableEq J]

theorem act1 : N.e (F.s 0 true) m n (TV N F.s a b c a' b' c' v) =
    if n = a then TV N F.s m b c a' b' c' v else 0 := by
  simp only [TV]; rw [e_app]
theorem act2 : N.e (F.s 1 true) m n (TV N F.s a b c a' b' c' v) =
    if n = b then TV N F.s a m c a' b' c' v else 0 := by
  simp only [TV]
  rw [F.cm (i := 1) (b := true) (i' := 0) (b' := true) (by decide), e_app]
  split_ifs <;> simp
theorem act3 : N.e (F.s 2 true) m n (TV N F.s a b c a' b' c' v) =
    if n = c then TV N F.s a b m a' b' c' v else 0 := by
  simp only [TV]
  rw [F.cm (i := 2) (b := true) (i' := 0) (b' := true) (by decide),
    F.cm (i := 2) (b := true) (i' := 1) (b' := true) (by decide), e_app]
  split_ifs <;> simp
theorem act4 : N.e (F.s 0 false) m n (TV N F.s a b c a' b' c' v) =
    if n = a' then TV N F.s a b c m b' c' v else 0 := by
  simp only [TV]
  rw [F.cm (i := 0) (b := false) (i' := 0) (b' := true) (by decide),
    F.cm (i := 0) (b := false) (i' := 1) (b' := true) (by decide),
    F.cm (i := 0) (b := false) (i' := 2) (b' := true) (by decide), e_app]
  split_ifs <;> simp
theorem act5 : N.e (F.s 1 false) m n (TV N F.s a b c a' b' c' v) =
    if n = b' then TV N F.s a b c a' m c' v else 0 := by
  simp only [TV]
  rw [F.cm (i := 1) (b := false) (i' := 0) (b' := true) (by decide),
    F.cm (i := 1) (b := false) (i' := 1) (b' := true) (by decide),
    F.cm (i := 1) (b := false) (i' := 2) (b' := true) (by decide),
    F.cm (i := 1) (b := false) (i' := 0) (b' := false) (by decide), e_app]
  split_ifs <;> simp
theorem act6 : N.e (F.s 2 false) m n (TV N F.s a b c a' b' c' v) =
    if n = c' then TV N F.s a b c a' b' m v else 0 := by
  simp only [TV]
  rw [F.cm (i := 2) (b := false) (i' := 0) (b' := true) (by decide),
    F.cm (i := 2) (b := false) (i' := 1) (b' := true) (by decide),
    F.cm (i := 2) (b := false) (i' := 2) (b' := true) (by decide),
    F.cm (i := 2) (b := false) (i' := 0) (b' := false) (by decide),
    F.cm (i := 2) (b := false) (i' := 1) (b' := false) (by decide), e_app]
  split_ifs <;> simp
theorem acto {n : ℕ} (hn : n ≠ 0) (i : Fin 3) (β : Bool) : N.e (F.s i β) m n F.o = 0 :=
  e_kill N (F.bo i β) m hn
end Act

omit [DecidableEq X] [DecidableEq Y] [DecidableEq W] [DecidableEq J] in
theorem TV_ne (a b c a' b' c' : ℕ) : TV N F.s a b c a' b' c' F.χ ≠ 0 := by
  intro h0
  have h1 := congrArg (fun v => N.e (F.s 0 true) 0 a (N.e (F.s 1 true) 0 b (N.e (F.s 2 true) 0 c
    (N.e (F.s 0 false) 0 a' (N.e (F.s 1 false) 0 b' (N.e (F.s 2 false) 0 c' v)))))) h0
  simp only [act1, act2, act3, act4, act5, act6, if_true, map_zero] at h1
  apply F.χ0
  simpa only [TV, F.bχ] using h1

/-- Operators of the cut `(p,q,r)`. -/
def E (p q r : Bool) : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → H →L[ℂ] H := U3 N (F.s 0 p) (F.s 1 q) (F.s 2 r)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq W] [DecidableEq J] in
theorem ne' {i i' : Fin 3} (hi : i ≠ i') (b b' : Bool) : F.s i b ≠ F.s i' b' := fun e =>
  hi (F.inj _ _ _ _ e).1

omit [DecidableEq X] [DecidableEq Y] [DecidableEq W] [DecidableEq J] in
theorem neb (i : Fin 3) (b : Bool) : F.s i b ≠ F.s i (!b) := fun e => by
  have := (F.inj _ _ _ _ e).2; cases b <;> simp at this

def reg (p q r : Bool) : Finset ι := {F.s 0 p} ∪ ({F.s 1 q} ∪ {F.s 2 r})

omit [DecidableEq X] [DecidableEq Y] [DecidableEq W] [DecidableEq J] in
theorem mE (p q r : Bool) : MU N (F.reg p q r) (F.E p q r) :=
  U3_mu N (F.ne' (by decide) _ _) (F.ne' (by decide) _ _) (F.ne' (by decide) _ _)

theorem full (p q r : Bool) (k l : (X × Y × W) ⊕ J) :
    F.E p q r (code (some k)) (code (some l)) (state N h) =
      F.E (!p) (!q) (!r) (code (some l)) (code (some k)) (state N h) ∧
    F.E p q r (code (some k)) (code (some k)) (state N h) ≠ 0 := by
  rw [F.eq]
  rcases k with ⟨x, y, w⟩ | j <;> rcases l with ⟨x', y', w'⟩ | j' <;> cases p <;> cases q <;>
    cases r <;>
  · simp only [E, U3, code, mul_apply_eq_comp, map_add, map_sum, act1, act2, act3, act4,
      act5, act6, F.acto _ (cw_ne0 _), F.acto _ (cj_ne0 _), apply_ite, map_zero, cx_inj, cw_inj,
      cj_inj, cx_ne1, (cx_ne1 _).symm, cw_ne_cj, (cw_ne_cj _ _).symm, cw_ne3, cj_ne3,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, if_false,
      Finset.sum_const_zero, add_zero, zero_add, Bool.not_true, Bool.not_false, ne_eq, F.TV_ne,
      not_false_eq_true, and_self, ite_self]

theorem fullZ (p q r : Bool) :
    F.E p q r (code (none : Option ((X × Y × W) ⊕ J))) (code (none : Option ((X × Y × W) ⊕ J)))
      (state N h) = F.E (!p) (!q) (!r) (code (none : Option ((X × Y × W) ⊕ J)))
        (code (none : Option ((X × Y × W) ⊕ J))) (state N h) := by
  rw [F.eq]
  cases p <;> cases q <;> cases r <;>
  · simp only [E, U3, code, mul_apply_eq_comp, map_add, map_sum, act1, act2, act3, act4,
      act5, act6, F.acto _ (show (3 : ℕ) ≠ 0 by decide), apply_ite, map_zero,
      (cx_ne1 _).symm, (cw_ne3 _).symm, (cj_ne3 _).symm, if_true, if_false,
      Finset.sum_const_zero, add_zero, zero_add, Bool.not_true, Bool.not_false, ite_self]

/-- **FR.** Présentation portée par le partage `(p,q,r)`.
**EN.** Presentation carried by the cut `(p,q,r)`. -/
def pres (p q r : Bool) : Pres N h ((X × Y × W) ⊕ J) where
  S := F.reg p q r
  S' := F.reg (!p) (!q) (!r)
  A := fun k l => F.E p q r (code (some k)) (code (some l))
  B := fun k l => F.E (!p) (!q) (!r) (code (some k)) (code (some l))
  Z := F.E p q r (code (none : Option ((X × Y × W) ⊕ J))) (code (none : Option ((X × Y × W) ⊕ J)))
  Z' := F.E (!p) (!q) (!r) (code (none : Option ((X × Y × W) ⊕ J)))
    (code (none : Option ((X × Y × W) ⊕ J)))
  dis := by
    simp only [reg, Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_singleton]
    exact ⟨⟨F.neb _ _, F.ne' (by decide) _ _, F.ne' (by decide) _ _⟩,
      ⟨F.ne' (by decide) _ _, F.neb _ _, F.ne' (by decide) _ _⟩,
      F.ne' (by decide) _ _, F.ne' (by decide) _ _, F.neb _ _⟩
  mA := (F.mE p q r).comp (fun k => code (some k)) (fun _ _ e => Option.some.inj (code_inj e))
  mB := (F.mE _ _ _).comp (fun k => code (some k)) (fun _ _ e => Option.some.inj (code_inj e))
  AB k l := (F.full p q r k l).1
  ne k := (F.full p q r k k).2
  Zm := (F.mE p q r).mem _ _
  Zs := (F.mE p q r).st _ _
  Zi := by rw [(F.mE p q r).mul, if_pos rfl]
  ZA k l := by rw [(F.mE p q r).mul, if_neg (fun e => by simpa using code_inj e)]
  Zm' := (F.mE _ _ _).mem _ _
  Zs' := (F.mE _ _ _).st _ _
  Zi' := by rw [(F.mE _ _ _).mul, if_pos rfl]
  ZB k l := by rw [(F.mE _ _ _).mul, if_neg (fun e => by simpa using code_inj e)]
  ZZ := F.fullZ p q r
end Frame

theorem exists_sites [Infinite ι] (R : Finset ι) : ∃ s : Fin 3 → Bool → ι,
    (∀ i b i' b', s i b = s i' b' → i = i' ∧ b = b') ∧ ∀ i b, s i b ∉ R := by
  have hinf : (↑R : Set ι)ᶜ.Infinite := R.finite_toSet.infinite_compl
  let f := hinf.natEmbedding
  let g : Fin 3 → Bool → ℕ := fun i b => 2 * (i : ℕ) + (if b then 1 else 0)
  refine ⟨fun i b => (f (g i b) : ι), fun i b i' b' e => ?_, fun i b => ?_⟩
  · have := f.injective (Subtype.ext e)
    simp only [g] at this
    constructor
    · ext; split_ifs at this <;> omega
    · cases b <;> cases b' <;> simp at this ⊢ <;> omega
  · exact fun h => (f (g i b)).2 (Finset.mem_coe.2 h)

theorem exists_frame [Infinite ι] {le : Rel N} (pr : Principles N le) {h : Hist N}
    (π : Pres N h ((X × Y × W) ⊕ J)) (k₀ : (X × Y × W) ⊕ J) :
    ∃ (h' : Hist N) (F : Frame N h' X Y W J), ∀ P hP,
      Eqv le (π.ev P hP) ((F.pres true true true).ev P hP) := by
  obtain ⟨s, sinj, sR⟩ := exists_sites (π.S ∪ π.S' ∪ sup N h)
  simp only [Finset.mem_union, not_or] at sR
  have sne : ∀ {i i' : Fin 3} {b b' : Bool}, (i ≠ i' ∨ b ≠ b') → s i b ≠ s i' b' := by
    intro i i' b b' d e
    obtain ⟨rfl, rfl⟩ := sinj _ _ _ _ e
    simp at d
  let R : Bool → Finset ι := fun b => {s 0 b} ∪ ({s 1 b} ∪ {s 2 b})
  let U : Bool → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → H →L[ℂ] H := fun b => U3 N (s 0 b) (s 1 b) (s 2 b)
  have mU : ∀ b, MU N (R b) (U b) := fun b =>
    U3_mu N (sne (Or.inl (by decide))) (sne (Or.inl (by decide))) (sne (Or.inl (by decide)))
  have dR : ∀ b T, (∀ i, s i b ∉ T) → Disjoint (R b) T := fun b T hT => by
    simp only [R, Finset.disjoint_union_left, Finset.disjoint_singleton_left]
    exact ⟨hT _, hT _, hT _⟩
  have b1 : ∀ i b, N.e (s i b) 0 0 (state N h) = state N h := fun i b => blank_state N h (sR i b).2
  obtain ⟨L1⟩ := load π k₀ (mU false) (0, 0, 0) code code_inj code_ne
    (dR _ _ fun i => (sR i _).1.1) (dR _ _ fun i => (sR i _).1.2)
    (by simp only [U, U3, mul_apply_eq_comp, b1])
  have b2 : ∀ i, N.e (s i true) 0 0 (state N (L1.g :: h)) = state N (L1.g :: h) := fun i => by
    refine blank_state N _ ?_
    simp only [sup, L1.gS, Finset.mem_union, not_or, R, Finset.mem_singleton]
    exact ⟨⟨(sR i _).1.2, sne (Or.inr (by decide)), sne (Or.inr (by decide)),
      sne (Or.inr (by decide))⟩, (sR i _).2⟩
  have d1 : Disjoint (R true) (R false) := dR _ _ fun i => by
    simp only [R, Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨sne (Or.inr (by decide)), sne (Or.inr (by decide)), sne (Or.inr (by decide))⟩
  obtain ⟨L2⟩ := load L1.π'.flip k₀ (mU true) (0, 0, 0) code code_inj code_ne
    (by change Disjoint _ L1.π'.S'; rw [L1.eS']; exact d1)
    (by change Disjoint _ L1.π'.S; rw [L1.eS]; exact dR _ _ fun i => (sR i _).1.1)
    (by simp only [U, U3, mul_apply_eq_comp, b2])
  set Ψ := state N h with hΨ
  have ev1 : ∀ T, (∀ i, s i false ∉ T) → ∀ A ∈ N.loc T, ∀ i, N.e (s i false) 0 0 (A Ψ) = A Ψ :=
    fun T hT A hA i => by
      rw [comm_apply (N.comm (by simpa using hT i) (N.e_mem _ _ _) hA), b1]
  have ev1t : ∀ T, (∀ i, s i true ∉ T) → ∀ A ∈ N.loc T, ∀ i, N.e (s i true) 0 0 (A Ψ) = A Ψ :=
    fun T hT A hA i => by
      rw [comm_apply (N.comm (by simpa using hT i) (N.e_mem _ _ _) hA), b1]
  have evb : ∀ A ∈ N.loc π.S', ∀ i b, N.e (s i b) 0 0 (A Ψ) = A Ψ := fun A hA i b => by
    cases b
    · exact ev1 _ (fun i => (sR i _).1.2) A hA i
    · exact ev1t _ (fun i => (sR i _).1.2) A hA i
  have thr : ∀ X, X ∈ N.loc π.S → X (state N (L1.g :: h)) = L1.g.U (X Ψ) := fun X hX =>
    comm_apply (N.comm (by
      rw [L1.gS]
      exact Finset.disjoint_union_right.2 ⟨π.dis, (dR _ _ fun i => (sR i _).1.1).symm⟩) hX
      L1.g.mem) Ψ
  have hAk : ∀ k l, π.A k l (state N (L1.g :: h)) =
      U false (code (some l)) (0, 0, 0) (π.B k₀ k Ψ) := fun k l => by
    rw [thr _ (π.mA.mem _ _), π.AB, L1.move]
  have hZ1 : π.Z (state N (L1.g :: h)) = U false (code (none : Option ((X × Y × W) ⊕ J))) (0, 0, 0) (π.Z' Ψ) := by
    rw [thr _ π.Zm, π.ZZ, L1.moveZ]
  have hTV : ∀ p q v, U true p (0, 0, 0) (U false q (0, 0, 0) v) =
      TV N s p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 v := fun p q v => by
    simp only [U, U3, mul_apply_eq_comp, TV]
  let o := Ψ - (∑ k, π.B k k Ψ + π.Z' Ψ)
  have heq : state N (L2.g :: L1.g :: h) =
      (∑ k : (X × Y × W) ⊕ J, TV N s (code (some k)).1 (code (some k)).2.1 (code (some k)).2.2
        (code (some k)).1 (code (some k)).2.1 (code (some k)).2.2 (π.B k₀ k₀ Ψ)) +
      TV N s 1 1 3 1 1 3 (π.Z' Ψ) + o := by
    have e2 := L2.eq
    have eB : L1.π'.flip.B = π.A := L1.eA
    have eZ' : L1.π'.flip.Z' = π.Z := L1.eZ
    rw [eB, eZ'] at e2
    rw [e2]
    simp only [hAk, hZ1, hTV]
    have e1 := L1.eq
    rw [e1]
    simp only [o, code]
    abel
  let F : Frame N (L2.g :: L1.g :: h) X Y W J := {
    s := s
    inj := sinj
    χ := π.B k₀ k₀ Ψ
    ζ := π.Z' Ψ
    o := o
    bχ := evb _ (π.mB.mem _ _)
    bζ := evb _ π.Zm'
    bo := fun i b => by
      simp only [o, map_sub, map_add, map_sum, b1, evb _ (π.mB.mem _ _), evb _ π.Zm']
    χ0 := by rw [← π.AB]; exact π.ne k₀
    eq := by
      rw [heq, Fintype.sum_sum_type]
      simp only [Fintype.sum_prod_type, code] }
  refine ⟨L2.g :: L1.g :: h, F, fun P hP => ?_⟩
  have q1 := L1.eqv pr (dR _ _ fun i => (sR i _).1.1) hP
  have q2 := L1.π'.flip_eqv pr hP
  have q3 := L2.eqv pr (by change Disjoint _ L1.π'.S'; rw [L1.eS']; exact d1) hP.transpose
  have q4 := L2.π'.flip_eqv pr hP.transpose
  have q := ((q1.trans' pr q2).trans' pr q3).trans' pr q4
  refine q.trans' pr ?_
  have : L2.π'.flip.ev Pᵀᵀ hP.transpose.transpose = (F.pres true true true).ev P hP := by
    refine Ev.ext' L2.eS' ?_
    change op L2.π'.B Pᵀᵀ + L2.π'.Z' = _
    rw [L2.eB, L2.eZ', transpose_transpose]; rfl
  rw [this]
  exact corr_refl pr _

end EverettianProbability.OrdinalBorn
