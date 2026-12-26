import Faces
import Darts

namespace Rings157
def bridges : List (Fin 6 × Fin 6) :=
  [(0,3),(0,5),(1,3),(1,4),(2,4),(2,5)]

theorem seam_decomposition :
    (faceDarts lateralFaces).Perm
      (boundaryDarts [0,1,2] ++ boundaryDarts [3,5,4] ++ bridges ++ bridges.map Prod.swap) := by
  decide

theorem block_decomposition :
    boundaryDarts [0,2,1] ++ boundaryDarts [9,10,11] ++ faceDarts pentagonFaces =
      TLMC157.orientedFaceEdges := by decide

theorem bridge_iff : ∀ a b : Fin 6, (a,b) ∈ bridges ↔ Octa.link a b := by
  unfold Octa.link
  decide

theorem mapped_seam {k : ℕ} (i : Fin (k-1)) :
    (faceDarts (lateralFaces.map (List.map (seamVertex i)))).Perm
      ((boundaryDarts [0,1,2] ++ boundaryDarts [3,5,4] ++ bridges ++ bridges.map Prod.swap).map
        (Prod.map (seamVertex i) (seamVertex i))) := by
  rw [faceDarts_map]
  exact seam_decomposition.map _
end Rings157
#print axioms Rings157.mapped_seam
