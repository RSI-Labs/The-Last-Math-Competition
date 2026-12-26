import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

namespace Sub1207

def moves (D : ℕ → Prop) [DecidablePred D] (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter D

theorem exists_not_mem (s : Finset ℕ) : ∃ n : ℕ, n ∉ s := by
  by_contra h
  push Not at h
  have hsub : Finset.range (s.card + 1) ⊆ s := by
    intro n hn
    exact h n
  have hc := Finset.card_le_card hsub
  simp at hc

noncomputable def mex (s : Finset ℕ) : ℕ := Nat.find (exists_not_mem s)

theorem mex_not_mem (s : Finset ℕ) : mex s ∉ s := Nat.find_spec (exists_not_mem s)

theorem mex_min (s : Finset ℕ) (k : ℕ) (hk : k < mex s) : k ∈ s := by
  by_contra hnot
  have hmin : mex s ≤ k := by
    simpa [mex] using (Nat.find_min' (exists_not_mem s) hnot)
  omega

noncomputable def grundy (D : ℕ → Prop) [DecidablePred D] (n : ℕ) : ℕ :=
  Nat.strongRecOn n (fun n ih =>
    mex ((moves D n).attach.image (fun k => ih (n - k.val) (by
      have hk := (Finset.mem_filter.mp k.property).1
      simp only [Finset.mem_Icc] at hk
      omega))))

noncomputable def successors (D : ℕ → Prop) [DecidablePred D] (n : ℕ) : Finset ℕ :=
  (moves D n).attach.image (fun k => grundy D (n - k.val))

theorem grundy_eq (D : ℕ → Prop) [DecidablePred D] (n : ℕ) :
    grundy D n = mex (successors D n) := by
  unfold grundy
  rw [Nat.strongRecOn_eq]
  rfl

theorem grundy_ne_of_move (D : ℕ → Prop) [DecidablePred D]
    {n k : ℕ} (hk : k ∈ moves D n) :
    grundy D n ≠ grundy D (n - k) := by
  intro heq
  have hmem : grundy D (n - k) ∈ successors D n := by
    apply Finset.mem_image.mpr
    exact ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩
  have hmem' : grundy D n ∈ successors D n := by simpa [heq] using hmem
  rw [grundy_eq] at hmem'
  exact mex_not_mem (successors D n) hmem'

theorem grundy_ne_of_legal_subtraction (D : ℕ → Prop) [DecidablePred D]
    {n k : ℕ} (hkD : D k) (hkpos : 1 ≤ k) (hkn : k ≤ n) :
    grundy D n ≠ grundy D (n - k) := by
  apply grundy_ne_of_move
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkpos, hkn⟩, hkD⟩

theorem grundy_le_move_count (D : ℕ → Prop) [DecidablePred D] (n : ℕ) :
    grundy D n ≤ (moves D n).card := by
  rw [grundy_eq]
  have hsub : Finset.range (mex (successors D n)) ⊆ successors D n := by
    intro x hx
    exact mex_min (successors D n) x (Finset.mem_range.mp hx)
  have hcard := Finset.card_le_card hsub
  have hcount : (Finset.range (mex (successors D n))).card = mex (successors D n) := by
    simp
  have himage : (successors D n).card ≤ (moves D n).card := by
    unfold successors
    calc
      _ ≤ ((moves D n).attach).card := Finset.card_image_le
      _ = (moves D n).card := by simp
  omega

theorem grundy_le_allowed_subtractions (D : ℕ → Prop) [DecidablePred D]
    (n : ℕ) :
    grundy D n ≤ ((Finset.Icc 1 n).filter D).card := by
  exact grundy_le_move_count D n

end Sub1207
