import Flat81
import Gap81
import Growth81

namespace Prime81

/-- No collection selected by any predicate can have this two-sided
growth law when the lengths counted are required to be prime integers.
In particular one may take primitive closed geodesics on a modular surface. -/
theorem conjecture81 {α : Type*} (length : α → ℝ) (primitive : α → Prop) :
    ¬ OfOrder (count length primitive) := by
  apply no_order
  intro d m
  obtain ⟨x,hm,hd,hx,hp⟩ := gap d m
  exact ⟨x,hm,hd,hx,flat length primitive x d hp⟩

end Prime81
#print axioms Prime81.conjecture81
