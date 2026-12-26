import Faces

namespace Rings157

theorem pentagonFaces_each_nodup : ∀ f ∈ pentagonFaces, f.Nodup := by decide

theorem lateralFaces_each_nodup : ∀ f ∈ lateralFaces, f.Nodup := by decide

theorem blockVertex_injective {k : ℕ} (i : Fin k) :
    Function.Injective (blockVertex i) := by
  intro a b h
  exact congrArg Prod.snd h

theorem seamVertex_injective {k : ℕ} (i : Fin (k - 1)) :
    Function.Injective (seamVertex i) := by
  intro a b h
  have hval : (seamVertex i a).2.val = (seamVertex i b).2.val := congrArg (fun v : Site k => v.2.val) h
  by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3
  · simp [seamVertex, ha, hb] at hval
    apply Fin.ext
    omega
  · simp [seamVertex, ha, hb] at hval
    omega
  · simp [seamVertex, ha, hb] at hval
    omega
  · simp [seamVertex, ha, hb] at hval
    apply Fin.ext
    omega

theorem mapped_pentagon_nodup {k : ℕ} (i : Fin k) :
    ∀ f ∈ pentagonFaces.map (List.map (blockVertex i)), f.Nodup := by
  intro f hf
  simp only [List.mem_map] at hf
  rcases hf with ⟨g, hg, rfl⟩
  exact (pentagonFaces_each_nodup g hg).map (blockVertex_injective i)

theorem mapped_lateral_nodup {k : ℕ} (i : Fin (k - 1)) :
    ∀ f ∈ lateralFaces.map (List.map (seamVertex i)), f.Nodup := by
  intro f hf
  simp only [List.mem_map] at hf
  rcases hf with ⟨g, hg, rfl⟩
  exact (lateralFaces_each_nodup g hg).map (seamVertex_injective i)

theorem endCaps_each_nodup (k : ℕ) : ∀ f ∈ endCapFaces k, f.Nodup := by
  intro f hf
  by_cases hk : 0 < k
  · simp [endCapFaces, hk] at hf
    rcases hf with h | h
    · rw [h]
      have hbase : ([0, 2, 1] : List (Fin 12)).Nodup := by decide
      exact hbase.map (blockVertex_injective ⟨0, by omega⟩)
    · rw [h]
      have hbase : ([9, 10, 11] : List (Fin 12)).Nodup := by decide
      exact hbase.map (blockVertex_injective ⟨k - 1, by omega⟩)
  · simp [endCapFaces, hk] at hf

theorem every_generated_face_nodup (k : ℕ) :
    ∀ f ∈ faces k, f.Nodup := by
  intro f hf
  simp only [faces, List.mem_append] at hf
  rcases hf with hb | hs
  · simp only [blockFaces, List.mem_flatMap] at hb
    rcases hb with ⟨i, _, hm⟩
    exact mapped_pentagon_nodup i f hm
  · rcases hs with hs | he
    · simp only [seamFaces, List.mem_flatMap] at hs
      rcases hs with ⟨i, _, hm⟩
      exact mapped_lateral_nodup i f hm
    · exact endCaps_each_nodup k f he

end Rings157
