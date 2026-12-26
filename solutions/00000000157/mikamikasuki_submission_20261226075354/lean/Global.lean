import Family
import Chain
import Matching
import Connect

namespace Rings157

/-- The vertices in the `i`th fiber (one copy of the 12-vertex block). -/
def fiber {k : ℕ} (i : ℕ) : Set (Site k) :=
  {v | v.1.val = i}

/-- Conditional global connectivity: once every surviving same-fiber pair can
be connected, the explicit surviving matching edges between consecutive fibers
make the entire surviving graph connected. -/
theorem global_survivors_connected_of_fibers {k : ℕ}
    (D : Finset (Site k)) (hD : D.card ≤ 2)
    (localConnected : ∀ i : ℕ, i < k → BlockConnected (@Adj k) D (fiber i)) :
    ∀ u v : Site k, u ∉ D → v ∉ D → Reach (@Adj k) D u v := by
  have localNat : ∀ i : ℕ, i < k → ∀ u v : Site k,
      u.1.val = i → u ∉ D → v.1.val = i → v ∉ D → Reach (@Adj k) D u v := by
    intro i hi u v hui huD hvi hvD
    exact localConnected i hi u v (by simpa [fiber] using hui) huD
      (by simpa [fiber] using hvi) hvD
  apply reach_all_survivors D localNat
  intro i hi
  let hifin : Fin k := ⟨i, by omega⟩
  have hifin_succ : hifin.val + 1 < k := by simpa [hifin] using hi
  obtain ⟨t, hadj, hleft, hright⟩ :=
    exists_surviving_matching_edge hifin hifin_succ D hD
  refine ⟨bottomMatch hifin t, topMatch hifin hifin_succ t, ?_, ?_, hadj, hleft, hright⟩
  · simp [bottomMatch, hifin]
  · simp [topMatch, hifin]

end Rings157
