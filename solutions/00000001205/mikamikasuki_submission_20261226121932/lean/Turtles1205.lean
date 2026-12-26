import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

namespace Turtles1205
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

abbrev Position := Finset ℕ
def weight (s : Position) := ∑ i ∈ s, (i+1)
def toggle (s : Position) (j : ℕ) := if j ∈ s then s.erase j else insert j s
def options (s : Position) : Finset Position :=
  s.biUnion fun i => insert (s.erase i) ((Finset.range i).image (toggle (s.erase i)))

lemma erase_weight {s : Position} {i : ℕ} (hi : i ∈ s) :
    weight (s.erase i) + (i+1) = weight s :=
  Finset.sum_erase_add _ (fun i => i+1) hi

lemma decreases {s t : Position} (h : t ∈ options s) : weight t < weight s := by
  obtain ⟨i,hi,ht⟩ := Finset.mem_biUnion.mp h
  have hw := erase_weight hi
  rcases Finset.mem_insert.mp ht with rfl | ht
  · omega
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
  have hji := Finset.mem_range.mp hj
  unfold toggle
  split
  · rename_i hm
    have := erase_weight hm
    omega
  · rename_i hm
    have he : weight (insert j (s.erase i)) = j+1 + weight (s.erase i) := by
      simp [weight,Finset.sum_insert hm]
    omega

noncomputable def sg (s : Position) : ℕ :=
  mex ((options s).attach.image fun t => sg t.val)
termination_by weight s
decreasing_by exact decreases t.property

theorem move_ne {s t : Position} (ht : t ∈ options s) : sg s ≠ sg t := by
  rw [sg]
  intro h
  apply mex_not_mem ((options s).attach.image fun t => sg t.val)
  rw [h]
  exact Finset.mem_image.mpr ⟨⟨t,ht⟩,Finset.mem_attach _ _,rfl⟩

noncomputable def allOn (n : ℕ) := sg (Finset.range n)

theorem adjacent (n : ℕ) : allOn (n+1) ≠ allOn n := by
  apply move_ne
  apply Finset.mem_biUnion.mpr
  refine ⟨n,Finset.mem_range.mpr (by omega),Finset.mem_insert.mpr (Or.inl ?_)⟩
  simp [Finset.range_add_one]
end Turtles1205
