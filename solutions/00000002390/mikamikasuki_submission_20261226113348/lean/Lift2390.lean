import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
open MeasureTheory Set
namespace Fractal2390
def liftSet (S : Set (AddCircle (1 : ℝ))) := Icc (0:ℝ) 1 ∩ ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' S
theorem liftSet_pos {S : Set (AddCircle (1 : ℝ))} (hs : IsClosed S) (hp : 0 < volume S) :
    0 < volume (liftSet S) := by
  have h := (AddCircle.measurePreserving_mk 1 0).measure_preimage hs.measurableSet.nullMeasurableSet
  rw [Measure.restrict_apply (hs.measurableSet.preimage (by fun_prop)), zero_add,
    inter_comm] at h
  rw [← h] at hp
  exact hp.trans_le (measure_mono (inter_subset_inter_left _ Ioc_subset_Icc_self))

theorem liftSet_compact {S : Set (AddCircle (1 : ℝ))} (hs : IsClosed S) :
    IsCompact (liftSet S) :=
  isCompact_Icc.inter_right (hs.preimage (by fun_prop))

theorem liftSet_empty {S : Set (AddCircle (1 : ℝ))} (he : interior S = ∅) :
    interior (liftSet S) = ∅ := by
  have ho : IsOpenMap ((↑) : ℝ → AddCircle (1 : ℝ)) := QuotientAddGroup.isOpenMap_coe
  apply Set.eq_empty_of_subset_empty
  rw [← preimage_empty (f := ((↑) : ℝ → AddCircle (1 : ℝ))), ← he]
  exact (interior_mono inter_subset_right).trans ho.interior_preimage_subset_preimage_interior

theorem vertical {K : Set (Fin 2 → ℝ)} (a : ℝ)
    (h : ∀ x : Fin 2 → ℝ, x 0 = a → x 1 ∈ Icc (0:ℝ) 1 → x ∈ K) :
    ¬ IsTotallyDisconnected K := by
  let f : ℝ → Fin 2 → ℝ := fun t i => if i = 0 then a else t
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    by_cases hi : i = 0 <;> simp [f, hi] <;> fun_prop
  intro hd
  have hs : f '' Icc (0:ℝ) 1 ⊆ K := by
    rintro _ ⟨t,ht,rfl⟩
    exact h _ (by simp [f]) (by simpa [f] using ht)
  have he := hd _ hs (isPreconnected_Icc.image f hc.continuousOn)
  have eq := he (mem_image_of_mem f (left_mem_Icc.mpr zero_le_one))
    (mem_image_of_mem f (right_mem_Icc.mpr zero_le_one))
  simpa [f] using congrFun eq 1

theorem thin {A : Set ℝ} (he : interior A = ∅) : IsTotallyDisconnected A := by
  intro t ht hc x hx y hy
  have avoid : ∀ a ∈ t, ∀ b ∈ t, ¬ a < b := by
    intro a ha b hb hab
    have hs : Ioo a b ⊆ A := Ioo_subset_Icc_self.trans ((hc.ordConnected.out ha hb).trans ht)
    have hn := (nonempty_Ioo.mpr hab).mono (interior_maximal hs isOpen_Ioo)
    rw [he] at hn
    exact not_nonempty_empty hn
  exact le_antisymm (not_lt.mp (avoid y hy x hx)) (not_lt.mp (avoid x hx y hy))

theorem thin_double {U : Set (AddCircle (1 : ℝ))} (hd : Dense U)
    {A : Set ℝ} (ha : ∀ x ∈ A, (2:ℕ) • (x : AddCircle (1 : ℝ)) ∉ U) :
    interior A = ∅ := by
  let f : ℝ → AddCircle (1 : ℝ) := fun x => ↑(2*x)
  have ho : IsOpenMap f := by
    have hm : IsOpenMap (fun x : ℝ => 2*x) := (Homeomorph.mulLeft₀ (2:ℝ) two_ne_zero).isOpenMap
    exact (show IsOpenMap ((↑) : ℝ → AddCircle (1 : ℝ)) from
      QuotientAddGroup.isOpenMap_coe).comp hm
  by_contra h
  obtain ⟨_,⟨x,hx,rfl⟩,hu⟩ := hd.inter_open_nonempty _ (ho _ isOpen_interior)
    ((nonempty_iff_ne_empty.mpr h).image f)
  apply ha x (interior_subset hx)
  simpa [f,two_mul,two_smul] using hu
end Fractal2390
