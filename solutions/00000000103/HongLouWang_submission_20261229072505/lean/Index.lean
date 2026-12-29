module

public import Logic
public import Table

@[expose] public section

namespace TLMC.P00000000103

variable {n : ℕ} {α : Type} {e : α → Fin n → ℕ} {x y : α → ℕ}

/-- Quantify over indices by guarding an ordinary quantifier with the power test. -/
lemma iex {R : α → ℕ → Prop}
    (h : D (extend e (fun i ↦ 2 ^ i)) (fun r ↦ R r.1 r.2)) :
    D e (fun r ↦ ∃ i, R r i) := by
  obtain ⟨a, ha⟩ := h
  have ht : D e (fun r ↦ ∃ b : ℕ, (∃ i : ℕ, b = 2 ^ i) ∧ a.holds (Fin.cons b (e r))) := by
    apply dex
    exact (here.power Nat.prime_two).and ⟨a, fun _ ↦ Iff.rfl⟩
  exact ht.iff fun r ↦ ⟨fun ⟨_, ⟨i, hi⟩, hb⟩ ↦ ⟨i, (ha (r,i)).mp (by rw [hi] at hb; exact hb)⟩,
    fun ⟨i, hi⟩ ↦ ⟨_, ⟨i, rfl⟩, (ha (r,i)).mpr hi⟩⟩

lemma iall {R : α → ℕ → Prop}
    (h : D (extend e (fun i ↦ 2 ^ i)) (fun r ↦ R r.1 r.2)) :
    D e (fun r ↦ ∀ i, R r i) :=
  (iex (R := fun r i ↦ ¬R r i) h.neg).neg.iff fun _ ↦ by simp

lemma E.eq (a : E e x) (b : E e y) : D e (fun r ↦ x r = y r) :=
  (T.eq a b).iff fun _ ↦ pow_right_inj₀ (by decide : 0 < (2 : ℕ)) (by decide)

lemma E.lt (a : E e x) (b : E e y) : D e (fun r ↦ x r < y r) :=
  (T.lt a b).iff fun _ ↦ Nat.pow_lt_pow_iff_right (by decide)

lemma E.zero (a : E e x) : D e (fun r ↦ x r = 0) := by
  have h : D e (fun r ↦ ∀ i : ℕ, ¬i < x r) := by
    apply iall
    exact (idx.lt a.w).neg
  exact h.iff fun r ↦ ⟨fun h ↦ Nat.eq_zero_of_not_pos (h 0), fun h ↦ by simp [h]⟩

lemma E.succ (a : E e x) : E e (fun r ↦ x r + 1) := by
  unfold E
  simp_rw [pow_succ, mul_two]
  exact T.add a a

/-- A graph that can be tested on any pair of represented indices. -/
def Rel (f : ℕ → ℕ → ℕ) := ∀ {n : ℕ} {α : Type} {e : α → Fin n → ℕ} {x y z : α → ℕ},
  E e x → E e y → E e z → D e (fun r ↦ f (x r) (y r) = z r)

def Graph (f : ℕ → ℕ) := ∀ {n : ℕ} {α : Type} {e : α → Fin n → ℕ} {x y : α → ℕ},
  E e x → E e y → D e (fun r ↦ f (x r) = y r)

def Step (g : ℕ → ℕ → ℕ → ℕ) := ∀ {n : ℕ} {α : Type} {e : α → Fin n → ℕ}
  {x i v w : α → ℕ}, E e x → E e i → E e v → E e w →
    D e (fun r ↦ g (x r) (i r) (v r) = w r)

/-- Each asserted entry must have a justification one time step earlier. -/
def Trace (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ → ℕ) (x m y : ℕ) : Prop :=
  ∃ B s t u o : ℕ, o = 0 ∧ Entry B s t u m y ∧
    (∀ j, Entry B s t u o j → f x = j) ∧
    ∀ i j, i < m → Entry B s t u (i+1) j → ∃ v, Entry B s t u i v ∧ g x i v = j

lemma trace_iff (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ → ℕ) (x m y : ℕ) :
    Trace f g x m y ↔ Nat.rec (f x) (g x) m = y := by
  let a : ℕ → ℕ := Nat.rec (f x) (g x)
  constructor
  · rintro ⟨B,s,t,u,_,rfl,hy,h0,hs⟩
    have sound (i : ℕ) (hi : i ≤ m) (j : ℕ) (hj : Entry B s t u i j) : a i = j := by
      induction i generalizing j with
      | zero => exact h0 j hj
      | succ i ih =>
        obtain ⟨v,hv,he⟩ := hs i j hi hj
        exact (congrArg (g x i) (ih (by omega) v hv)).trans he
    exact sound m le_rfl y hy
  · intro h
    obtain ⟨B,s,t,u,ht⟩ := table a m
    refine ⟨B,s,t,u,0,rfl,(ht m y le_rfl).mpr h.symm,fun j hj ↦
      ((ht 0 j (Nat.zero_le _)).mp hj).symm, fun i j hi hj ↦ ?_⟩
    exact ⟨a i, (ht i _ hi.le).mpr rfl, ((ht _ _ hi).mp hj).symm⟩

end TLMC.P00000000103
