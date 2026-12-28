import Std

/-!
Finite graph order, ordinary coloring, and correspondence coloring.
All color lists of size q are locally labelled by Fin q. The clique inside
each list is implicit because a coloring chooses exactly one label per list.
-/
namespace DPGap

structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loopless : ∀ x, ¬ adj x x

variable {V W : Type} {G : Graph V} {q r : Nat}

def HasOrder (V : Type) (n : Nat) : Prop :=
  ∃ f : V → Fin n, (∀ x y, f x = f y → x = y) ∧ ∀ i, ∃ x, f x = i

def Colorable (G : Graph V) (q : Nat) : Prop :=
  ∃ c : V → Fin q, ∀ x y, G.adj x y → c x ≠ c y

/-- A matching of forbidden pairs on each edge. Symmetry gives uniqueness
in the other coordinate as well. Partial and empty matchings are allowed. -/
structure Cover (G : Graph V) (q : Nat) where
  ban : V → V → Fin q → Fin q → Prop
  edge : ∀ {x y a b}, ban x y a b → G.adj x y
  symm : ∀ {x y a b}, ban x y a b → ban y x b a
  matching : ∀ {x y a b b'}, ban x y a b → ban x y a b' → b = b'

def Good (C : Cover G q) (c : V → Fin q) : Prop :=
  ∀ x y, ¬ C.ban x y (c x) (c y)

def DPColorable (G : Graph V) (q : Nat) : Prop :=
  ∀ C : Cover G q, ∃ c, Good C c

def Least (P : Nat → Prop) (n : Nat) : Prop :=
  P n ∧ ∀ m, P m → n ≤ m

def Chromatic (G : Graph V) := Least (Colorable G)
def DPChromatic (G : Graph V) := Least (DPColorable G)

/-- The difference is k, with no truncated subtraction. -/
def Realizes (k n : Nat) : Prop :=
  ∃ (V : Type) (G : Graph V) (a : Nat),
    HasOrder V n ∧ Chromatic G a ∧ DPChromatic G (a+k)

def MinOrder (k : Nat) := Least (Realizes k)

theorem ordinary_of_dp (h : DPColorable G q) : Colorable G q := by
  let C : Cover G q :=
    { ban := fun x y a b => G.adj x y ∧ a = b
      edge := fun h => h.1
      symm := fun h => ⟨G.symm h.1, h.2.symm⟩
      matching := fun h h' => h.2.symm.trans h'.2 }
  obtain ⟨c, hc⟩ := h C
  exact ⟨c, fun x y e eq => hc x y ⟨e, eq⟩⟩

theorem gapNonnegative (ordinary : Chromatic G q) (dp : DPChromatic G r) : q ≤ r :=
  ordinary.2 r (ordinary_of_dp dp.1)

/-- Pull a cover back along a vertex map reflecting adjacency and
injections of the smaller color lists into the original ones. -/
theorem restrictLists {H : Graph W} (h : DPColorable H q) (C : Cover G r)
    (f : W → V) (induced : ∀ x y, G.adj (f x) (f y) → H.adj x y)
    (e : W → Fin q → Fin r) (inj : ∀ x a b, e x a = e x b → a = b) :
    ∃ c : W → Fin q, ∀ x y, ¬ C.ban (f x) (f y) (e x (c x)) (e y (c y)) := by
  apply h
    { ban := fun x y a b => C.ban (f x) (f y) (e x a) (e y b)
      edge := fun h => induced _ _ (C.edge h)
      symm := fun h => C.symm h
      matching := fun h h' => inj _ _ _ (C.matching h h') }

theorem dpMono (h : DPColorable G q) (le : q ≤ r) : DPColorable G r := by
  intro C
  obtain ⟨c, hc⟩ := restrictLists h C id (fun _ _ a => a)
    (fun _ => Fin.castLE le) (fun _ i j eq =>
      Fin.ext (show (i.castLE le).val = (j.castLE le).val from congrArg Fin.val eq))
  exact ⟨fun x => Fin.castLE le (c x), hc⟩

/-- After fixing one color at z, at most one label is lost at x. -/
theorem available (C : Cover G (q+1)) (z x : V) (a : Fin (q+1)) :
    ∃ e : Fin q → Fin (q+1), (∀ i j, e i = e j → i = j) ∧
      ∀ i, ¬ C.ban z x a (e i) := by
  classical
  by_cases h : ∃ b, C.ban z x a b
  · obtain ⟨b, hb⟩ := h
    let e := fun i : Fin q => if i.castSucc = b then Fin.last q else i.castSucc
    have ne (i : Fin q) : i.castSucc ≠ Fin.last q := by
      intro eq
      have : i.val = q := congrArg Fin.val eq
      omega
    refine ⟨e, ?_, ?_⟩
    · intro i j eq
      unfold e at eq
      split at eq <;> split at eq
      · rename_i hi hj
        exact Fin.castSucc_inj.mp (hi.trans hj.symm)
      · exact False.elim (ne j eq.symm)
      · exact False.elim (ne i eq)
      · exact Fin.castSucc_inj.mp eq
    · intro i hi
      have eq : e i = b := C.matching hi hb
      unfold e at eq
      split at eq
      · rename_i he
        exact ne i (he.trans eq.symm)
      · contradiction
  exact ⟨Fin.castSucc, fun _ _ eq => Fin.castSucc_inj.mp eq, fun _ hi => h ⟨_, hi⟩⟩

end DPGap
