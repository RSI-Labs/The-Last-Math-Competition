import Std

namespace Bramble3951

variable {V T I : Type} {E : V → V → Prop}

/-- Connectivity via closure under single steps within the vertex set. -/
def Connected (E : V → V → Prop) (S : V → Prop) : Prop :=
  (∃ v, S v) ∧ ∀ P : V → Prop, (∃ v, S v ∧ P v) →
    (∀ x y, S x → S y → E x y → P x → P y) → ∀ v, S v → P v

structure Bramble (E : V → V → Prop) (S : I → V → Prop) : Prop where
  conn : ∀ i, Connected E (S i)
  touch : ∀ i j, ∃ x y, S i x ∧ S j y ∧ (x = y ∨ E x y)

/-- A rooted decomposition in cut form. For the edge above t, a vertex
occurring on both sides belongs to both endpoint bags. Only the properties
of the ancestor relation used below are required. -/
structure Decomp (E : V → V → Prop) (T : Type) (k : Nat) where
  bag : T → List V
  small : ∀ t, (bag t).length ≤ k + 1
  cover : ∀ v, ∃ t, v ∈ bag t
  edge : ∀ x y, E x y → ∃ t, x ∈ bag t ∧ y ∈ bag t
  depth : T → Nat
  bounded : ∃ n, ∀ t, depth t ≤ n
  anc : T → T → Prop
  refl : ∀ t, anc t t
  deeper : ∀ t u, anc t u → depth u ≤ depth t → u = t
  cut : ∀ t b, ¬anc t b → ∃ p, depth p < depth t ∧
    ∀ a c v, anc t a → ¬anc t c → v ∈ bag a → v ∈ bag c →
      v ∈ bag t ∧ v ∈ bag p

variable {k : Nat} (D : Decomp E T k) {S : I → V → Prop}

def Meets (A : V → Prop) (t : T) : Prop := ∃ v, A v ∧ v ∈ D.bag t

theorem crossing {A : V → Prop} (h : Connected E A) {a b t : T}
    (ha : Meets D A a) (hb : Meets D A b) (inside : D.anc t a)
    (outside : ¬D.anc t b) :
    Meets D A t ∧ ∃ p, D.depth p < D.depth t ∧ Meets D A p := by
  classical
  obtain ⟨p, hp, sep⟩ := D.cut t b outside
  suffices ∃ v, A v ∧ v ∈ D.bag t ∧ v ∈ D.bag p by
    obtain ⟨v, hv, ht, hvp⟩ := this
    exact ⟨⟨v, hv, ht⟩, p, hp, v, hv, hvp⟩
  apply Classical.byContradiction
  intro none
  let P := fun v => ∃ u, D.anc t u ∧ v ∈ D.bag u
  have force : ∀ v u, A v → P v → v ∈ D.bag u → D.anc t u := by
    rintro v u hv ⟨w, hw, vw⟩ vu
    exact Classical.byContradiction fun hu => none ⟨v, hv, sep w u v hw hu vw vu⟩
  obtain ⟨x, hx, xa⟩ := ha
  obtain ⟨y, hy, yb⟩ := hb
  have all := h.2 P ⟨x, hx, a, inside, xa⟩ (by
    intro v w hv _ e pv
    obtain ⟨u, vu, wu⟩ := D.edge v w e
    exact ⟨u, force v u hv pv vu, wu⟩)
  exact outside (force y b hy (all y hy) yb)

theorem extreme {X : Type} (P : X → Prop) (f : X → Nat) (n : Nat)
    (h : ∃ x, P x ∧ f x ≤ n) : ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  classical
  induction n with
  | zero =>
    obtain ⟨x, px, hx⟩ := h
    exact ⟨x, px, fun _ _ => by omega⟩
  | succ n ih =>
    by_cases q : ∃ x, P x ∧ f x ≤ n
    · exact ih q
    obtain ⟨x, px, hx⟩ := h
    refine ⟨x, px, fun y py => ?_⟩
    have : ¬ f y ≤ n := fun e => q ⟨y, py, e⟩
    omega

theorem commonBag (B : Bramble E S) [Nonempty I] :
    ∃ t, ∀ i, Meets D (S i) t := by
  classical
  have top : ∀ i, ∃ t, Meets D (S i) t ∧
      ∀ u, Meets D (S i) u → D.depth t ≤ D.depth u := by
    intro i
    obtain ⟨v, hv⟩ := (B.conn i).1
    obtain ⟨t, vt⟩ := D.cover v
    exact extreme _ D.depth (D.depth t) ⟨t, ⟨v, hv, vt⟩, Nat.le_refl _⟩
  let r i := Classical.choose (top i)
  have spec := fun i => Classical.choose_spec (top i)
  obtain ⟨n, bound⟩ := D.bounded
  obtain ⟨i, _, mx⟩ := extreme (fun _ : I => True) (fun j => n - D.depth (r j))
    n ⟨Classical.choice (inferInstance : Nonempty I), trivial, Nat.sub_le _ _⟩
  refine ⟨r i, fun j => ?_⟩
  obtain ⟨x, y, hx, hy, e⟩ := B.touch i j
  have both : ∃ u, Meets D (S i) u ∧ Meets D (S j) u := by
    rcases e with eq | adj
    · subst y
      obtain ⟨u, xu⟩ := D.cover x
      exact ⟨u, ⟨x, hx, xu⟩, x, hy, xu⟩
    obtain ⟨u, xu, yu⟩ := D.edge x y adj
    exact ⟨u, ⟨x, hx, xu⟩, y, hy, yu⟩
  obtain ⟨u, iu, ju⟩ := both
  have inside : D.anc (r i) u := by
    apply Classical.byContradiction
    intro out
    obtain ⟨p, lt, hit⟩ := (crossing D (B.conn i) (spec i).1 iu (D.refl _) out).2
    exact Nat.not_lt_of_ge ((spec i).2 p hit) lt
  by_cases h : D.anc (r i) (r j)
  · have le : D.depth (r j) ≤ D.depth (r i) := by
      have m : n - D.depth (r i) ≤ n - D.depth (r j) := mx j trivial
      have := bound (r j)
      omega
    rw [← D.deeper _ _ h le]
    exact (spec j).1
  exact (crossing D (B.conn j) ju (spec j).1 inside h).1

def Hits (S : I → V → Prop) (L : List V) : Prop :=
  ∀ i, ∃ v, S i v ∧ v ∈ L

def OrderIs (S : I → V → Prop) (q : Nat) : Prop :=
  ∃ L, Hits S L ∧ (∀ M, Hits S M → L.length ≤ M.length) ∧ L.length - 1 = q

include D in
theorem orderBound (B : Bramble E S) {q : Nat} (h : OrderIs S q) : q ≤ k := by
  obtain ⟨L, _, least, eq⟩ := h
  by_cases hi : Nonempty I
  · obtain ⟨t, ht⟩ := commonBag D B
    have le := Nat.le_trans (least (D.bag t) ht) (D.small t)
    omega
  have le := least [] (fun i => False.elim (hi ⟨i⟩))
  change L.length ≤ 0 at le
  omega

include D in
theorem impossible (B : Bramble E S) : ¬ OrderIs S (k+1) := by
  intro h
  have := orderBound D B h
  omega

/-- Even allowing different ambient graphs for different representatives,
there cannot be a single representative. No minimality or distinctness needed. -/
def Representatives (k n : Nat) : Prop :=
  ∀ _ : Fin n, ∃ (V T I : Type) (E : V → V → Prop) (S : I → V → Prop),
    Nonempty (Decomp E T k) ∧ Bramble E S ∧ OrderIs S (k+1)

theorem zeroCount (k n : Nat) : Representatives k n ↔ n = 0 := by
  constructor
  · intro h
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨_, _, _, _, _, ⟨d⟩, b, q⟩ := h ⟨0, pos⟩
    exact impossible d b q
  · rintro rfl i
    exact Fin.elim0 i

theorem disproof_00000003951 :
    ¬ ∃ f : Nat → Nat, (∀ k, Representatives k (f k)) ∧
      (∃ N, ∀ k, N ≤ k → 0 < f k) := by
  rintro ⟨f, reps, N, pos⟩
  exact (Nat.ne_of_gt (pos N (Nat.le_refl _))) ((zeroCount N _).mp (reps N))

end Bramble3951

#print axioms Bramble3951.commonBag
#print axioms Bramble3951.orderBound
#print axioms Bramble3951.impossible
#print axioms Bramble3951.zeroCount
#print axioms Bramble3951.disproof_00000003951
