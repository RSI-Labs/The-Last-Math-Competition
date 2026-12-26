import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Count
namespace Rings157
def boundaryDarts {V : Type} (L : List V) : List (V × V) := L.zip (L.rotate 1)
def faceDarts {V : Type} (F : List (List V)) := F.flatMap boundaryDarts
variable {V W : Type}

theorem zip_map_both (f : V → W) (L M : List V) :
    (L.map f).zip (M.map f) = (L.zip M).map (Prod.map f f) := by
  induction L generalizing M with
  | nil => simp
  | cons a l ih =>
    cases M with
    | nil => simp
    | cons b m => simp [ih]

theorem darts_map (f : V → W) (L : List V) :
    boundaryDarts (L.map f) = (boundaryDarts L).map (Prod.map f f) := by
  unfold boundaryDarts
  rw [← List.map_rotate, zip_map_both]

theorem faceDarts_map (f : V → W) (F : List (List V)) :
    faceDarts (F.map (List.map f)) = (faceDarts F).map (Prod.map f f) := by
  induction F with
  | nil => rfl
  | cons l rest ih =>
    unfold faceDarts at *
    simp only [List.map_cons, List.flatMap_cons, List.map_append, darts_map, ih]

theorem dart_count_map [DecidableEq V] [DecidableEq W] (f : V → W)
    (hf : Function.Injective f) (F : List (List V)) (a b : V) :
    (faceDarts (F.map (List.map f))).count (f a, f b) =
    (faceDarts F).count (a,b) := by
  rw [faceDarts_map]
  have hi : Function.Injective (Prod.map f f) := by
    rintro ⟨p,q⟩ ⟨r,s⟩ he
    simp only [Prod.map_apply, Prod.mk.injEq] at he
    exact Prod.ext (hf he.1) (hf he.2)
  exact List.count_map_of_injective (faceDarts F) (Prod.map f f) hi (a,b)

end Rings157

namespace Rings157
variable {I V : Type} [BEq V]

theorem count_dart_bands (L : List I) (F : I → List (List V)) (d : V × V) :
    (faceDarts (L.flatMap F)).count d =
    (L.map fun i => (faceDarts (F i)).count d).sum := by
  induction L with
  | nil => simp [faceDarts]
  | cons a l ih =>
    unfold faceDarts at *
    simp only [List.flatMap_cons, List.flatMap_append, List.count_append,
      List.map_cons, List.sum_cons, ih]

theorem dart_split (F G : List (List V)) (d : V × V) :
    (faceDarts (F ++ G)).count d =
    (faceDarts F).count d + (faceDarts G).count d := by
  simp [faceDarts]

omit [BEq V] in
theorem dart_length (F : List (List V)) :
    (faceDarts F).length = (F.map List.length).sum := by
  induction F with
  | nil => rfl
  | cons a l ih =>
    change (boundaryDarts a ++ faceDarts l).length = _
    simp [ih, boundaryDarts]

end Rings157
