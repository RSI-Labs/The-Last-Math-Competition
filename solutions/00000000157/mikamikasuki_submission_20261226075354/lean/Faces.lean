import Block
import Bands
import Octa
import Lean.Elab.Tactic.Omega

namespace Rings157

/-- Embed a vertex of one finite block in its disjoint row. -/
def blockVertex {k : ℕ} (i : Fin k) (u : Fin 12) : Site k := (i, u)

/-- Embed an octahedral seam vertex: indices 0–2 lie on the bottom of block
`i`, and 3–5 lie on the top of block `i+1`. -/
def seamVertex {k : ℕ} (i : Fin (k - 1)) (v : Fin 6) : Site k :=
  if hv : v.val < 3 then
    (⟨i.val, by omega⟩, ⟨v.val + 9, by omega⟩)
  else
    (⟨i.val + 1, by omega⟩, ⟨v.val - 3, by omega⟩)

/-- The six pentagons of the block. Its two triangular caps are glued to
neighboring seams or retained only at the two ends of the chain. -/
def pentagonFaces : List (List (Fin 12)) :=
  [ [0, 1, 5, 4, 3], [1, 2, 7, 6, 5], [2, 0, 3, 8, 7],
    [9, 4, 5, 6, 10], [10, 6, 7, 8, 11], [11, 8, 3, 4, 9] ]

/-- The six lateral triangles of the octahedral seam; its two caps are omitted. -/
def lateralFaces : List (List (Fin 6)) :=
  [ [0, 1, 3], [1, 2, 4], [2, 0, 5],
    [3, 1, 4], [4, 2, 5], [5, 0, 3] ]

noncomputable def blockFaces (k : ℕ) : List (List (Site k)) :=
  (Finset.univ : Finset (Fin k)).toList.flatMap fun i =>
    pentagonFaces.map (List.map (blockVertex i))

noncomputable def seamFaces (k : ℕ) : List (List (Site k)) :=
  (Finset.univ : Finset (Fin (k - 1))).toList.flatMap fun i =>
    lateralFaces.map (List.map (seamVertex i))

def endCapFaces (k : ℕ) : List (List (Site k)) :=
  if hk : 0 < k then
    let first : Fin k := ⟨0, by omega⟩
    let last : Fin k := ⟨k - 1, by omega⟩
    [List.map (blockVertex first) [0, 2, 1],
      List.map (blockVertex last) [9, 10, 11]]
  else []

/-- Six pentagons per block, six lateral triangles per seam, and just the
exterior cap at each end of a nonempty chain. -/
noncomputable def faces (k : ℕ) : List (List (Site k)) :=
  blockFaces k ++ (seamFaces k ++ endCapFaces k)

theorem pentagon_face_length : ∀ f ∈ pentagonFaces, f.length = 5 := by decide

theorem lateral_face_length : ∀ f ∈ lateralFaces, f.length = 3 := by decide

theorem block_face_length (k : ℕ) (i : Fin k) :
    ∀ f ∈ pentagonFaces.map (List.map (blockVertex i)), f.length = 5 := by
  intro f hf
  simp only [List.mem_map] at hf
  rcases hf with ⟨g, hg, rfl⟩
  rw [List.length_map]
  exact pentagon_face_length g hg

theorem seam_face_length (k : ℕ) (i : Fin (k - 1)) :
    ∀ f ∈ lateralFaces.map (List.map (seamVertex i)), f.length = 3 := by
  intro f hf
  simp only [List.mem_map] at hf
  rcases hf with ⟨g, hg, rfl⟩
  rw [List.length_map]
  exact lateral_face_length g hg

theorem end_cap_lengths (k : ℕ) : ∀ f ∈ endCapFaces k, f.length = 3 := by
  by_cases hk : 0 < k
  · simp [endCapFaces, hk]
  · simp [endCapFaces, hk]

theorem full_face_lengths (k : ℕ) :
    ∀ f ∈ faces k, f.length = 3 ∨ f.length = 5 := by
  intro f hf
  simp only [faces, List.mem_append] at hf
  rcases hf with hb | hs
  · simp only [blockFaces, List.mem_flatMap] at hb
    rcases hb with ⟨i, hi, hmem⟩
    exact Or.inr (block_face_length k i f hmem)
  · rcases hs with hseam | hend
    · simp only [seamFaces, List.mem_flatMap] at hseam
      rcases hseam with ⟨i, hi, hmem⟩
      exact Or.inl (seam_face_length k i f hmem)
    · exact Or.inl (end_cap_lengths k f hend)

end Rings157
