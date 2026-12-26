import Window


namespace Window101


/-- Put the first sequence on the left window and the translate of the second
sequence on the right window, setting the intervening coordinates to false. -/
def joinSeq (r n : ℤ) (x y : ℤ → Bool) : ℤ → Bool := fun k =>
  if -r ≤ k ∧ k ≤ r then x k
  else if n-r ≤ k ∧ k ≤ n+r then y (k-n)
  else false

/-- Two good windows can be joined across a sufficiently wide false gap. -/
theorem join_good {S : Set ℕ} {x y : ℤ → Bool}
    (hx : Good S x) (hy : Good S y)
    {r n : ℤ} (hr : 1 ≤ r) (hn : 6*r < n) :
    ∃ z : ℤ → Bool,
      (∀ i : ℤ, -r ≤ i → i ≤ r → z i = x i) ∧
      (∀ i : ℤ, -r ≤ i → i ≤ r → z (i+n) = y i) ∧
      Good S z := by
  classical
  let z := joinSeq r n x y
  have hsep : r < n-r := by omega
  have hzleft (i : ℤ) (hi : -r ≤ i ∧ i ≤ r) : z i = x i := by
    simp [z, joinSeq, hi]
  have hzright (i : ℤ) (hi : -r ≤ i ∧ i ≤ r) : z (i+n) = y i := by
    have hnot : ¬(-r ≤ i+n ∧ i+n ≤ r) := by omega
    have hwindow : n-r ≤ i+n ∧ i+n ≤ n+r := by omega
    simp [z, joinSeq, hnot, hwindow]
  have hzgap (k : ℤ) (hk₁ : r < k) (hk₂ : k < n-r) : z k = false := by
    have hleft : ¬(-r ≤ k ∧ k ≤ r) := by omega
    have hright : ¬(n-r ≤ k ∧ k ≤ n+r) := by omega
    simp only [z, joinSeq, if_neg hleft, if_neg hright]
  have hzsupport (k : ℤ) (hk : z k = true) :
      (-r ≤ k ∧ k ≤ r) ∨ (n-r ≤ k ∧ k ≤ n+r) := by
    by_cases hleft : -r ≤ k ∧ k ≤ r
    · exact Or.inl hleft
    · by_cases hright : n-r ≤ k ∧ k ≤ n+r
      · exact Or.inr hright
      · simp only [z, joinSeq, if_neg hleft, if_neg hright, Bool.false_eq_true] at hk
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i hi₁ hi₂
    exact hzleft i ⟨hi₁, hi₂⟩
  · intro i hi₁ hi₂
    exact hzright i ⟨hi₁, hi₂⟩
  · intro a b h hpos hlen ha hb hcover
    have hab : a < b := by omega
    rcases hzsupport a ha with haL | haR
    all_goals rcases hzsupport b hb with hbL | hbR
    · have hxa : x a = true := by simpa [z, joinSeq, haL] using ha
      have hxb : x b = true := by simpa [z, joinSeq, hbL] using hb
      have hcoverX : ∀ i : ℤ, a ≤ i → i+h ≤ b →
          ∃ j : ℤ, i < j ∧ j ≤ i+h ∧ x j = true := by
        intro i hi hih
        obtain ⟨j, hij, hji, hzj⟩ := hcover i hi hih
        have hjL : -r ≤ j ∧ j ≤ r := by omega
        exact ⟨j, hij, hji, by simpa [z, joinSeq, hjL] using hzj⟩
      obtain ⟨s, hsS, hsone, hpat⟩ := hx a b h hpos hlen hxa hxb hcoverX
      refine ⟨s, hsS, hsone, ?_⟩
      intro j haj hjb
      have hjL : -r ≤ j ∧ j ≤ r := by omega
      simpa [z, joinSeq, hjL] using hpat j haj hjb
    · have haL' := haL.2
      have hbR' := hbR.1
      have hspan : b-a ≤ n+2*r := by omega
      have hgap : n-2*r ≤ h := by
        by_cases hlarge : b < r+h
        · omega
        · have hbound : r+h ≤ b := by omega
          obtain ⟨j, hij, hji, hzj⟩ := hcover r haL' hbound
          have hjR : n-r ≤ j := by
            by_contra hnR
            have hf := hzgap j hij (by omega)
            rw [hf] at hzj
            contradiction
          omega
      have hscale : n+2*r < 2*(n-2*r) := by omega
      have hscale' : 2*(n-2*r) ≤ 2*h := by omega
      omega
    · omega
    · have hya : y (a-n) = true := by
        have hnot : ¬(-r ≤ a ∧ a ≤ r) := by omega
        simpa [z, joinSeq, hnot, haR] using ha
      have hyb : y (b-n) = true := by
        have hnot : ¬(-r ≤ b ∧ b ≤ r) := by omega
        simpa [z, joinSeq, hnot, hbR] using hb
      have hlenY : 2*h < (b-n)-(a-n) := by omega
      have hcoverY : ∀ i : ℤ, a-n ≤ i → i+h ≤ b-n →
          ∃ j : ℤ, i < j ∧ j ≤ i+h ∧ y j = true := by
        intro i hi hih
        obtain ⟨j, hij, hji, hzj⟩ := hcover (i+n) (by omega) (by omega)
        have hjR : n-r ≤ j ∧ j ≤ n+r := by omega
        have hyj : y (j-n) = true := by
          have hnot : ¬(-r ≤ j ∧ j ≤ r) := by omega
          simpa [z, joinSeq, hnot, hjR] using hzj
        exact ⟨j-n, by omega, by omega, hyj⟩
      obtain ⟨s, hsS, hsone, hpat⟩ :=
        hy (a-n) (b-n) h hpos hlenY hya hyb hcoverY
      refine ⟨s, hsS, hsone, ?_⟩
      intro j haj hjb
      have hjR : n-r ≤ j ∧ j ≤ n+r := by omega
      have hnot : ¬(-r ≤ j ∧ j ≤ r) := by omega
      have hpatj := hpat (j-n) (by omega) (by omega)
      have hshift : (j-n)-(a-n) = j-a := by omega
      simpa [z, joinSeq, hnot, hjR, hshift] using hpatj

end Window101

#print axioms Window101.join_good
