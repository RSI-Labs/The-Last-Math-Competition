module

public import Index
public import Represent

@[expose] public section

namespace TLMC.P00000000103

set_option maxHeartbeats 2000000

variable {n : ℕ} {α : Type} {e : α → Fin n → ℕ} {x y z : α → ℕ}

lemma dTrace {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ → ℕ} (hf : Graph f) (hg : Step g)
    (hx : E e x) (hy : E e y) (hz : E e z) : D e (fun r ↦ Trace f g (x r) (y r) (z r)) := by
  unfold Trace
  apply dex
  apply dex
  apply dex
  apply dex
  apply iex
  apply D.and idx.zero
  apply D.and
  · exact dEntry here.w.w.w.w here.w.w.w here.w.w here.w hy.w.w.w.w.w hz.w.w.w.w.w
  apply D.and
  · apply iall
    apply D.imp
    · exact dEntry here.w.w.w.w.w here.w.w.w.w here.w.w.w here.w.w idx.w idx
    exact hf hx.w.w.w.w.w.w idx
  apply iall
  apply iall
  apply D.imp
  · exact idx.w.lt hy.w.w.w.w.w.w.w
  apply D.imp
  · exact dEntry here.w.w.w.w.w.w here.w.w.w.w.w here.w.w.w.w here.w.w.w idx.w.succ idx
  apply iex
  apply D.and
  · exact dEntry here.w.w.w.w.w.w.w here.w.w.w.w.w.w here.w.w.w.w.w here.w.w.w.w idx.w.w idx
  exact hg hx.w.w.w.w.w.w.w.w idx.w.w idx idx.w

lemma recursion {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ → ℕ} (hf : Graph f) (hg : Step g) :
    Rel (fun x m ↦ Nat.rec (f x) (g x) m) := by
  intro n α e x y z hx hy hz
  exact (dTrace hf hg hx hy hz).iff fun _ ↦ trace_iff _ _ _ _ _

lemma plus : Rel (· + ·) := by
  intro n α e x y z hx hy hz
  refine (recursion (f := id) (g := fun _ _ v ↦ v + 1)
    (fun a b ↦ a.eq b) (fun _ _ a b ↦ a.succ.eq b)
    hx hy hz).iff fun r ↦ ?_
  suffices ∀ m : ℕ, Nat.rec (motive := fun _ ↦ ℕ) (x r) (fun _ v ↦ v + 1) m = x r + m by
    exact iff_of_eq (congrArg (· = z r) (this (y r)))
  intro m
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ ih

lemma times : Rel (· * ·) := by
  intro n α e x y z hx hy hz
  refine (recursion (f := fun _ ↦ 0) (g := fun x _ v ↦ v + x)
    (fun _ b ↦ b.zero.iff fun _ ↦ eq_comm) (fun a _ v b ↦ plus v a b)
    hx hy hz).iff fun r ↦ ?_
  suffices ∀ m : ℕ, Nat.rec (motive := fun _ ↦ ℕ) 0 (fun _ v ↦ v + x r) m = x r * m by
    exact iff_of_eq (congrArg (· = z r) (this (y r)))
  intro m
  induction m <;> simp [*, Nat.mul_succ]

lemma pairing : Rel Nat.pair := by
  intro n α e x y z hx hy hz
  have h : D e (fun r ↦ (x r < y r ∧ ∃ t, y r * y r = t ∧ t + x r = z r) ∨
      (¬ x r < y r) ∧ ∃ t u, x r * x r = t ∧ t + x r = u ∧ u + y r = z r) := by
    apply D.or
    · apply D.and (hx.lt hy)
      apply iex
      exact (times hy.w hy.w idx).and (plus idx hx.w hz.w)
    apply D.and (hx.lt hy).neg
    apply iex
    apply iex
    exact (times hx.w.w hx.w.w idx.w).and
      ((plus idx.w hx.w.w idx).and (plus idx hy.w.w hz.w.w))
  exact h.iff fun r ↦ by by_cases hr : x r < y r <;> simp [Nat.pair, hr]


lemma unpack {f : ℕ → ℕ → ℕ} (h : Rel f) : Graph (Nat.unpaired f) := by
  intro n α e x y hx hy
  have d : D e (fun r ↦ ∃ a b, Nat.pair a b = x r ∧ f a b = y r) := by
    apply iex
    apply iex
    exact (pairing idx.w idx hx.w.w).and (h idx.w idx hy.w.w)
  refine d.iff fun r ↦ ⟨?_, fun he ↦ ⟨_, _, Nat.pair_unpair (x r), he⟩⟩
  rintro ⟨a,b,hp,he⟩
  simpa [Nat.unpaired, ← hp] using he

lemma pairedStep {g : ℕ → ℕ} (h : Graph g) :
    Step (fun x i v ↦ g (Nat.pair x (Nat.pair i v))) := by
  intro n α e x i v w hx hi hv hw
  have d : D e (fun r ↦ ∃ a b, Nat.pair (i r) (v r) = a ∧ Nat.pair (x r) a = b ∧
      g b = w r) := by
    apply iex
    apply iex
    exact (pairing hi.w.w hv.w.w idx.w).and
      ((pairing hx.w.w idx.w idx).and (h idx hw.w.w))
  exact d.iff fun r ↦ by simp

/-- All primitive recursive functions have first-order graphs on the index sort. -/
theorem represent {f : ℕ → ℕ} (h : Nat.Primrec f) : Graph f := by
  induction h with
  | zero => exact fun _ b ↦ b.zero.iff fun _ ↦ eq_comm
  | succ => exact fun a b ↦ a.succ.eq b
  | left => exact unpack (f := fun a _ ↦ a) (fun a _ b ↦ a.eq b)
  | right => exact unpack (f := fun _ a ↦ a) (fun _ a b ↦ a.eq b)
  | @pair f g _ _ hf hg =>
    intro n α e x y hx hy
    have d : D e (fun r ↦ ∃ a b, f (x r) = a ∧ g (x r) = b ∧ Nat.pair a b = y r) := by
      apply iex
      apply iex
      exact (hf hx.w.w idx.w).and ((hg hx.w.w idx).and (pairing idx.w idx hy.w.w))
    exact d.iff fun r ↦ by simp
  | @comp f g _ _ hf hg =>
    intro n α e x y hx hy
    have d : D e (fun r ↦ ∃ a, g (x r) = a ∧ f a = y r) := by
      apply iex
      exact (hg hx.w idx).and (hf idx hy.w)
    exact d.iff fun r ↦ by simp
  | @prec f g _ _ hf hg =>
    exact unpack (f := fun x m ↦ Nat.rec (motive := fun _ ↦ ℕ) (f x)
      (fun i v ↦ g (Nat.pair x (Nat.pair i v))) m)
      (recursion (f := f) (g := fun x i v ↦ g (Nat.pair x (Nat.pair i v))) hf (pairedStep hg))

end TLMC.P00000000103
