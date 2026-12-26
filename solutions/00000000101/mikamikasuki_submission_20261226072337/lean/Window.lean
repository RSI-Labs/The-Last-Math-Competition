import Subshift

namespace Window101

/-- A window `(a,b)` is dense at scale `h` when every interval of length `h`
inside it contains a one strictly after its left endpoint. -/
def DenseAt (x : ℤ → Bool) (a b h : ℤ) : Prop :=
  ∀ i : ℤ, a ≤ i → i + h ≤ b →
    ∃ j : ℤ, i < j ∧ j ≤ i + h ∧ x j = true

/-- The finite-window conclusion required by the conjecture's rule. -/
def WindowConclusion (S : Set ℕ) (x : ℤ → Bool) (a b _h : ℤ) : Prop :=
  ∃ s : ℕ, s ∈ S ∧ 1 < s ∧
    ∀ j : ℤ, a ≤ j → j ≤ b →
      (x j = true ↔ (s : ℤ) ∣ j - a)

/-- A sequence satisfies the rule: a long interval with ones at both ends
and no gap longer than `h` must be exactly one residue class of step `s∈S`.
-/
def Good (S : Set ℕ) (x : ℤ → Bool) : Prop :=
  ∀ (a b h : ℤ), 0 < h → 2 * h < b - a →
    x a = true → x b = true → DenseAt x a b h →
      WindowConclusion S x a b h

/-- Agreement on a closed interval preserves the window conclusion and density
predicates, hence preserves the local implication. -/
theorem windowRule_congr (S : Set ℕ) (x y : ℤ → Bool) (a b h : ℤ)
    (hab : a ≤ b)
    (hxy : ∀ j : ℤ, a ≤ j → j ≤ b → x j = y j) :
    (0 < h → 2 * h < b - a →
      x a = true → x b = true → DenseAt x a b h →
        WindowConclusion S x a b h) ↔
    (0 < h → 2 * h < b - a →
      y a = true → y b = true → DenseAt y a b h →
        WindowConclusion S y a b h) := by
  constructor
  · intro hx hpos hspan hya hyb hgap
    have hxa : x a = true := by simpa [hxy a le_rfl hab] using hya
    have hxb : x b = true := by simpa [hxy b hab le_rfl] using hyb
    have hgapx : DenseAt x a b h := by
      intro i hai hih
      obtain ⟨j, hij, hji, hyj⟩ := hgap i hai hih
      have haj : a ≤ j := le_trans hai (le_of_lt hij)
      have hjb : j ≤ b := le_trans hji hih
      refine ⟨j, hij, hji, ?_⟩
      rw [hxy j haj hjb]
      exact hyj
    obtain ⟨s, hs, hsone, hperiod⟩ := hx hpos hspan hxa hxb hgapx
    refine ⟨s, hs, hsone, ?_⟩
    intro j haj hjb
    have hp := hperiod j haj hjb
    rw [← hxy j haj hjb]
    exact hp
  · intro hy hpos hspan hxa hxb hgap
    have hya : y a = true := by simpa [hxy a le_rfl hab] using hxa
    have hyb : y b = true := by simpa [hxy b hab le_rfl] using hxb
    have hgapy : DenseAt y a b h := by
      intro i hai hih
      obtain ⟨j, hij, hji, hxj⟩ := hgap i hai hih
      have haj : a ≤ j := le_trans hai (le_of_lt hij)
      have hjb : j ≤ b := le_trans hji hih
      refine ⟨j, hij, hji, ?_⟩
      rw [← hxy j haj hjb]
      exact hxj
    obtain ⟨s, hs, hsone, hperiod⟩ := hy hpos hspan hya hyb hgapy
    refine ⟨s, hs, hsone, ?_⟩
    intro j haj hjb
    have hp := hperiod j haj hjb
    rw [hxy j haj hjb]
    exact hp

theorem isOpen_not_good (S : Set ℕ) : IsOpen {x : ℤ → Bool | ¬ Good S x} := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hx' : ¬ Good S x := hx
  unfold Good at hx'
  simp only [not_forall] at hx'
  rcases hx' with ⟨a, b, h, hpos, hspan, hxa, hxb, hgap, hno⟩
  let U : Set (ℤ → Bool) := FiniteForbiddenSubshifts.occurrenceCylinder
    (Finset.Icc a b) x 0
  have hUopen : IsOpen U := by
    dsimp [U]
    exact FiniteForbiddenSubshifts.isOpen_occurrenceCylinder (Finset.Icc a b) x 0
  have hxU : x ∈ U := by
    simp [U, FiniteForbiddenSubshifts.occurrenceCylinder]
  refine Filter.mem_of_superset (hUopen.mem_nhds hxU) ?_
  intro y hyU
  have hxy : ∀ j : ℤ, a ≤ j → j ≤ b → x j = y j := by
    intro j haj hjb
    have hj : j ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨haj, hjb⟩
    have hval := hyU j hj
    simpa [U, FiniteForbiddenSubshifts.occurrenceCylinder] using hval.symm
  have hab : a ≤ b := by omega
  intro hygood
  have hyRule := hygood a b h
  have hxRule := (windowRule_congr S x y a b h hab hxy).mpr hyRule
  exact hno (hxRule hpos hspan hxa hxb hgap)

def shift (x : ℤ → Bool) : ℤ → Bool := fun i => x (i + 1)

theorem good_shift_iff (S : Set ℕ) (x : ℤ → Bool) :
    Good S x ↔ Good S (shift x) := by
  constructor
  · intro hx a b h hpos hspan hleft hright hdense
    have hleft' : x (a + 1) = true := by simpa [shift] using hleft
    have hright' : x (b + 1) = true := by simpa [shift] using hright
    have hdense' : DenseAt x (a + 1) (b + 1) h := by
      intro i hi1 hi2
      obtain ⟨j, hij, hji, hj⟩ := hdense (i - 1) (by omega) (by omega)
      refine ⟨j + 1, by omega, by omega, ?_⟩
      simpa [shift] using hj
    obtain ⟨s, hs, hsone, hperiod⟩ := hx (a + 1) (b + 1) h hpos (by omega)
      hleft' hright' hdense'
    refine ⟨s, hs, hsone, ?_⟩
    intro j haj hjb
    have hp := hperiod (j + 1) (by omega) (by omega)
    have heq : (j + 1) - (a + 1) = j - a := by omega
    rw [heq] at hp
    simpa [shift] using hp
  · intro hx a b h hpos hspan hleft hright hdense
    have hleft' : shift x (a - 1) = true := by
      simpa [shift] using hleft
    have hright' : shift x (b - 1) = true := by
      simpa [shift] using hright
    have hdense' : DenseAt (shift x) (a - 1) (b - 1) h := by
      intro i hi1 hi2
      obtain ⟨j, hij, hji, hj⟩ := hdense (i + 1) (by omega) (by omega)
      refine ⟨j - 1, by omega, by omega, ?_⟩
      simpa [shift] using hj
    obtain ⟨s, hs, hsone, hperiod⟩ := hx (a - 1) (b - 1) h hpos (by omega)
      hleft' hright' hdense'
    refine ⟨s, hs, hsone, ?_⟩
    intro j haj hjb
    have hp := hperiod (j - 1) (by omega) (by omega)
    have heq : (j - 1) - (a - 1) = j - a := by omega
    rw [heq] at hp
    simpa [shift] using hp

theorem shift_preimage_good (S : Set ℕ) :
    shift ⁻¹' {x : ℤ → Bool | Good S x} = {x | Good S x} := by
  ext x
  exact (good_shift_iff S x).symm


theorem shift_image_good (S : Set ℕ) :
    shift '' {x : ℤ → Bool | Good S x} = {x | Good S x} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (good_shift_iff S y).mp hy
  · intro hx
    let y : ℤ → Bool := fun i => x (i - 1)
    have he : shift y = x := by
      funext i
      simp [shift, y]
    refine ⟨y, ?_, he⟩
    apply (good_shift_iff S y).mpr
    simpa [he] using hx

end Window101
