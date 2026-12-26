import FlatModel88
open Filter Topology
namespace Period88
variable {X : Type} [TopologicalSpace X] {u v w : X → ℝ} {x : X} {a b : ℝ}

def Slope (u v : X → ℝ) (x : X) (a : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, v y - v x = a * (u y - u x)

def Varies (u : X → ℝ) (x : X) : Prop :=
  ∃ᶠ y in 𝓝 x, u y ≠ u x

theorem Slope.unique (h : Slope u v x a) (k : Slope u v x b) (hn : Varies u x) :
    a = b := by
  obtain ⟨y,hy,ha,hb⟩ := (hn.and_eventually (h.and k)).exists
  exact mul_right_cancel₀ (sub_ne_zero.mpr hy) (ha.symm.trans hb)

theorem Slope.chain (h : Slope u v x a) (k : Slope v w x b) : Slope u w x (a*b) := by
  filter_upwards [h,k] with y hy ky
  rw [ky,hy]
  ring

theorem Slope.pull (F : X → X) (hf : Continuous F) (h : Slope u v (F x) a) :
    Slope (u ∘ F) (v ∘ F) x a := (hf.continuousAt.eventually h)

noncomputable def orientation (u v : X → ℝ) (p : ℝ) (x : X) : Bool := by
  classical
  exact decide (Slope u v x (signR true * p))

theorem orientation_eq {p : ℝ} (hp : 0 < p) (hn : Varies u x)
    (e : Bool) (h : Slope u v x (signR e * p)) : orientation u v p x = e := by
  classical
  cases e
  · have hh : ¬ Slope u v x (signR true * p) := by
      intro k
      have he := h.unique k hn
      simp [signR] at he
      linarith
    simp [orientation,hh]
  · simp [orientation,h]

theorem slope_of_eq {U : Set X} (ho : IsOpen U) (hx : x ∈ U)
    (c : ℝ) (h : ∀ y ∈ U, v y = a * u y + c) : Slope u v x a := by
  filter_upwards [ho.mem_nhds hx] with y hy
  rw [h y hy,h x hx]
  ring

theorem chart_varies (D : OpenPartialHomeomorph X (ℝ × ℝ)) (hx : x ∈ D.source) :
    Varies (fun y => (D y).1) x := by
  intro h
  have hh : ∀ᶠ y in 𝓝 x, (D y).1 = (D x).1 := by simpa using h
  have h1 : ∀ᶠ z in 𝓝 (D x), (D (D.symm z)).1 = (D x).1 :=
    ((D.symm.continuousOn _ (D.map_source hx)).continuousAt (D.open_target.mem_nhds (D.map_source hx))).eventually (by simpa [D.left_inv hx] using hh)
  have h2 : ∀ᶠ z in 𝓝 (D x), z.1 = (D x).1 := by
    filter_upwards [h1,D.open_target.mem_nhds (D.map_source hx)] with z hz ht
    rwa [D.right_inv ht] at hz
  have hc : Continuous (fun t : ℝ => (t,(D x).2)) := continuous_id.prodMk continuous_const
  have h3 : ∀ᶠ t in 𝓝 (D x).1, t = (D x).1 := hc.continuousAt.eventually h2
  have h4 : ∀ᶠ t in 𝓝[>] (D x).1, (D x).1 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,he⟩ := (h4.and (h3.filter_mono nhdsWithin_le_nhds)).exists
  exact (ne_of_gt ht) he

theorem compatible_slopes {u' v' : X → ℝ} {F : X → X} (hf : Continuous F)
    {p : ℝ} (hp : 0 < p) (hn : Varies u x) {i j k : Bool}
    (h : Slope u u' x (signR i)) (m : Slope u' (v' ∘ F) x (signR j * p))
    (k' : Slope v' v (F x) (signR k)) :
    orientation u (v ∘ F) p x = (i ^^ j ^^ k) := by
  apply orientation_eq hp hn
  rw [sign_mul,sign_mul]
  convert (h.chain m).chain (Slope.pull F hf k') using 1
  ring
end Period88
