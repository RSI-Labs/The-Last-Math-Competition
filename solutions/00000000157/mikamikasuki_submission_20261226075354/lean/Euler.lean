import Faces
import Mathlib.Data.Fintype.Card

namespace Rings157

theorem constant_band_length {α β : Type} (L : List α) (f : α → List β)
    (d : ℕ) (hf : ∀ a, (f a).length = d) :
    (L.flatMap f).length = L.length*d := by
  induction L with
  | nil => simp
  | cons a l ih => simp [ih, hf, Nat.add_mul, Nat.add_comm]

theorem pentagon_count (k : ℕ) : (blockFaces k).length = k*6 := by
  unfold blockFaces
  rw [constant_band_length _ _ 6 (by intro a; rw [List.length_map]; rfl)]
  simp

theorem lateral_count (k : ℕ) : (seamFaces k).length = (k-1)*6 := by
  unfold seamFaces
  rw [constant_band_length _ _ 6 (by intro a; rw [List.length_map]; rfl)]
  simp

theorem cap_count (k : ℕ) (hk : 0 < k) : (endCapFaces k).length = 2 := by
  simp [endCapFaces, hk]

theorem face_count (k : ℕ) (hk : 0 < k) : (faces k).length + 4 = 12*k := by
  simp only [faces, List.length_append, pentagon_count, lateral_count, cap_count k hk]
  omega

def boundaryLength {α : Type} (L : List (List α)) : ℕ := (L.map List.length).sum

theorem boundary_add {α : Type} (L M : List (List α)) :
    boundaryLength (L++M) = boundaryLength L + boundaryLength M := by
  simp [boundaryLength]

theorem boundary_const {α : Type} (L : List (List α)) (d : ℕ)
    (h : ∀ f ∈ L, f.length = d) : boundaryLength L = L.length*d := by
  induction L with
  | nil => simp [boundaryLength]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun f hf => h f (by simp [hf]))
    unfold boundaryLength at *
    simp [ha, hl, Nat.add_mul, Nat.add_comm]

theorem boundary_count (k : ℕ) (hk : 0 < k) :
    boundaryLength (faces k) + 12 = 48*k := by
  have hp : ∀ f ∈ blockFaces k, f.length = 5 := by
    intro f hf
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hf
    exact block_face_length k i f hi
  have hl : ∀ f ∈ seamFaces k, f.length = 3 := by
    intro f hf
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hf
    exact seam_face_length k i f hi
  simp only [faces, boundary_add, boundary_const _ 5 hp, boundary_const _ 3 hl,
    boundary_const _ 3 (end_cap_lengths k), pentagon_count, lateral_count, cap_count k hk]
  omega

theorem sphere_count (k : ℕ) (hk : 0 < k) :
    2 * (Fintype.card (Site k) + (faces k).length) = boundaryLength (faces k) + 4 := by
  rw [site_order]
  have := face_count k hk
  have := boundary_count k hk
  omega

end Rings157
#print axioms Rings157.sphere_count
