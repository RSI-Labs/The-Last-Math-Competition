import Templates

namespace Rings157

/-- The seam's oriented darts split into the two triangular cap boundaries and
the bridge darts, with each bridge also appearing in reverse orientation. -/
theorem mapped_seam_parts {k : ℕ} (i : Fin (k - 1)) :
    (faceDarts (lateralFaces.map (List.map (seamVertex i)))).Perm
      (boundaryDarts ([0, 1, 2].map (seamVertex i)) ++
        boundaryDarts ([3, 5, 4].map (seamVertex i)) ++
        bridges.map (Prod.map (seamVertex i) (seamVertex i)) ++
        (bridges.map Prod.swap).map
          (Prod.map (seamVertex i) (seamVertex i))) := by
  have h := mapped_seam i
  simpa only [List.map_append, darts_map] using h

/-- A lower-to-upper octahedral link is exactly an `across` edge after
embedding the lower and upper vertices in their corresponding seam rows. -/
theorem seam_across_iff {k : ℕ} (i : Fin (k - 1)) (a b : Fin 3) :
    across (seamVertex i ⟨a.val, by omega⟩).2
      (seamVertex i ⟨b.val + 3, by omega⟩).2 ↔
      Octa.edge ⟨a.val, by omega⟩ ⟨b.val + 3, by omega⟩ := by
  have hlow : a.val < 3 := a.isLt
  have hhigh : ¬ b.val + 3 < 3 := by omega
  simpa [seamVertex, hlow, hhigh] using (Octa.attachment a b).symm

/-- The explicitly listed forward bridge darts are precisely the mapped
lower-to-upper octahedral links. -/
theorem bridge_dart_across {k : ℕ} (i : Fin (k - 1))
    (a b : Fin 6) (hab : (a, b) ∈ bridges) :
    across (seamVertex i a).2 (seamVertex i b).2 := by
  have hlink : Octa.link a b := (bridge_iff a b).mp hab
  have ha : a.val < 3 := hlink.1
  have hb : 3 ≤ b.val := hlink.2.1
  let a' : Fin 3 := ⟨a.val, by omega⟩
  let b' : Fin 3 := ⟨b.val - 3, by omega⟩
  have haeq : a = ⟨a'.val, by omega⟩ := by
    apply Fin.ext
    rfl
  have hbeq : b = ⟨b'.val + 3, by omega⟩ := by
    apply Fin.ext
    dsimp [b']
    omega
  rw [haeq, hbeq]
  apply (seam_across_iff i a' b').mpr
  apply Or.inr
  apply Or.inl
  change Octa.link (⟨a'.val, by omega⟩ : Fin 6)
    ⟨b'.val + 3, by omega⟩
  rw [← haeq, ← hbeq]
  exact hlink

end Rings157
