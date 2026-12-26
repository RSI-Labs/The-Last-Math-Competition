import Corners
import Faces
namespace Rings157

def labelFaces : List (List (Fin 12)) :=
  pentagonFaces ++ [[9,10,0],[10,11,1],[11,9,2],[0,10,1],[1,11,2],[2,9,0],
    [0,2,1],[9,10,11]]

set_option maxRecDepth 8192 in
theorem label_asym :
    ∀ t ∈ cornerFaceDarts labelFaces, (t.2.2,t.2.1,t.1) ∉ cornerFaceDarts labelFaces := by
  decide

theorem project_face {k : ℕ} (f : List (Site k)) (hf : f ∈ faces k) :
    f.map Prod.snd ∈ labelFaces := by
  simp only [faces,List.mem_append] at hf
  rcases hf with h | h | h
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hi
    apply List.mem_append_left
    simpa [List.map_map,Function.comp_def,blockVertex] using hg
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hi
    simp only [lateralFaces,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> apply List.mem_append_right <;>
      simp [seamVertex]
  · unfold endCapFaces at h
    split at h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> simp [blockVertex,labelFaces]
    · contradiction

theorem zip_bimap {A B C D : Type} (f : A → C) (g : B → D) (L : List A) (M : List B) :
    (L.map f).zip (M.map g) = (L.zip M).map (Prod.map f g) := by
  induction L generalizing M with
  | nil => simp
  | cons a l ih => cases M <;> simp [ih]

theorem project_corner {k : ℕ} (x v y : Site k)
    (h : (x,v,y) ∈ cornerFaceDarts (faces k)) :
    (x.2,v.2,y.2) ∈ cornerFaceDarts labelFaces := by
  obtain ⟨f,hf,ht⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨_,project_face f hf,?_⟩
  rw [corners, ← List.map_rotate, ← List.map_rotate, zip_bimap, zip_bimap]
  exact List.mem_map.mpr ⟨_,ht,rfl⟩

theorem no_reverse {k : ℕ} (v x y : Site k)
    (h : (x,v,y) ∈ cornerFaceDarts (faces k)) :
    (y,v,x) ∉ cornerFaceDarts (faces k) :=
  fun g => label_asym _ (project_corner x v y h) (project_corner y v x g)
end Rings157
#print axioms Rings157.no_reverse
