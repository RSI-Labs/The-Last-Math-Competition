import Mathlib

namespace TLMC.P00000000091

private lemma squareFactor {x y z : ℤ} (h : IsCoprime x y) (hx : 0 < x)
    (he : x * y = z ^ 2) : ∃ r : ℤ, x = r ^ 2 := by
  obtain ⟨r, hr⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp h) he
  exact ⟨r, hr.resolve_right (by nlinarith [sq_nonneg r])⟩

private lemma fourthFactor {x y z : ℤ} (h : IsCoprime x y) (hx : 0 < x) (hy : 0 < y)
    (he : x * y = z ^ 4) : ∃ r : ℤ, x = r ^ 4 := by
  have e : x * y = (z ^ 2) ^ 2 := by rw [he]; ring
  obtain ⟨u, hu⟩ := squareFactor h hx e
  obtain ⟨v, hv⟩ := squareFactor h.symm hy ((mul_comm y x).trans e)
  have hu' : x = |u| ^ 2 := by rw [sq_abs, hu]
  have hv' : y = |v| ^ 2 := by rw [sq_abs, hv]
  have hc : IsCoprime |u| |v| := by
    apply IsCoprime.mono _ _ h
    · rw [hu', sq]; exact dvd_mul_right _ _
    · rw [hv', sq]; exact dvd_mul_right _ _
  have hs : |u| * |v| = z ^ 2 := by
    have eq : (|u| * |v|) ^ 2 = (z ^ 2) ^ 2 := by rw [mul_pow, ← hu', ← hv', e]
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp eq
  obtain ⟨r, hr⟩ := squareFactor hc (abs_pos.mpr (by intro h0; rw [h0] at hu; simp_all)) hs
  exact ⟨r, by rw [hu', hr]; ring⟩

private lemma splitFactors {x y k : ℤ} (h : IsCoprime x y) (hx : 0 < x) (hy : 0 < y)
    (he : x * y = 3 * k ^ 4) (hd : 3 ∣ y) :
    ∃ s t : ℤ, x = s ^ 4 ∧ y = 3 * t ^ 4 ∧ k ^ 2 = s ^ 2 * t ^ 2 := by
  obtain ⟨v, rfl⟩ := hd
  have hv : 0 < v := by omega
  have he' : x * v = k ^ 4 := by linarith
  obtain ⟨s, hs⟩ := fourthFactor h.of_mul_right_right hx hv he'
  obtain ⟨t, ht⟩ := fourthFactor h.of_mul_right_right.symm hv hx ((mul_comm v x).trans he')
  refine ⟨s, t, hs, by rw [ht], ?_⟩
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [hs, ht] at he'
  linear_combination -he'

private lemma sqModFour (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rw [sq, Int.mul_emod]
  have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> decide

private lemma fourthModFour (x : ℤ) : x ^ 4 % 4 = 0 ∨ x ^ 4 % 4 = 1 := by
  rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]
  exact sqModFour _

-- Modulo four distinguishes which factor carries the coefficient three.
private lemma orderedFactors {x y k m : ℤ} (h : IsCoprime x y) (hx : 0 < x) (hy : 0 < y)
    (he : x * y = 3 * k ^ 4) (hl : x - y = m ^ 2 - 2 * k ^ 2) (hm : m % 2 = 1) :
    ∃ s t : ℤ, x = s ^ 4 ∧ y = 3 * t ^ 4 ∧ k ^ 2 = s ^ 2 * t ^ 2 := by
  have hm4 : m ^ 2 % 4 = 1 := by
    have em : m ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hm]; decide
    have := sqModFour m
    omega
  have hd : (3 : ℤ) ∣ x * y := he.symm ▸ dvd_mul_right _ _
  rcases (show Prime (3 : ℤ) by norm_num).dvd_or_dvd hd with hx3 | hy3
  · obtain ⟨s, t, hs, ht, -⟩ := splitFactors h.symm hy hx ((mul_comm y x).trans he) hx3
    have hk : k ^ 4 % 2 = 0 := by
      have hxy : x % 2 = 0 ∨ y % 2 = 0 := by omega
      have h0 : (x * y) % 2 = 0 := by
        rw [Int.mul_emod]; rcases hxy with h0 | h0 <;> simp [h0]
      omega
    have hk' : k ^ 2 % 2 = 0 := by
      rw [show k ^ 4 = k ^ 2 * k ^ 2 by ring, Int.mul_emod] at hk
      by_contra h0
      rw [show k ^ 2 % 2 = 1 by omega] at hk
      contradiction
    have := fourthModFour s
    have := fourthModFour t
    omega
  · exact splitFactors h hx hy he hy3

private lemma coprimeFactors {x y k m : ℤ} (h : IsCoprime m k)
    (he : x * y = 3 * k ^ 4) (hl : x - y = m ^ 2 - 2 * k ^ 2) : IsCoprime x y := by
  have hc : IsCoprime (x - y) k := by
    rw [hl, show m ^ 2 - 2 * k ^ 2 = m ^ 2 + (-2 * k) * k by ring]
    exact h.pow_left.add_mul_right_left _
  let g : ℤ := Int.gcd x y
  have gx : g ∣ x := Int.gcd_dvd_left _ _
  have gy : g ∣ y := Int.gcd_dvd_right _ _
  have hg : IsCoprime g k := hc.of_isCoprime_of_dvd_left (dvd_sub gx gy)
  have hg3 : g ∣ 3 := hg.pow_right.dvd_of_dvd_mul_right (he ▸ dvd_mul_of_dvd_left gx y :
    g ∣ 3 * k ^ 4)
  have hgn : (Int.gcd x y) ∣ 3 := by unfold g at hg3; exact_mod_cast hg3
  rcases (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd _ hgn with h1 | h3
  · exact Int.isCoprime_iff_gcd_eq_one.mpr h1
  have eg : g = 3 := by simp [g, h3]
  rw [eg] at gx gy hg
  obtain ⟨u, rfl⟩ := gx
  obtain ⟨v, rfl⟩ := gy
  have h3k : (3 : ℤ) ∣ k ^ 4 := ⟨u * v, by linarith⟩
  have hh : IsUnit (3 : ℤ) := hg.pow_right.isUnit_of_dvd h3k
  exact ((show Prime (3 : ℤ) by norm_num).not_isUnit hh).elim

private lemma smallerSquares {s t m : ℤ} (h : IsCoprime (s ^ 4) (3 * t ^ 4))
    (ht : t ≠ 0) (hm : m % 2 = 1) (he : (s ^ 2 - t ^ 2) * (s ^ 2 + 3 * t ^ 2) = m ^ 2) :
    ∃ r q : ℤ, r ≠ 0 ∧ r ^ 2 + t ^ 2 = s ^ 2 ∧ r ^ 2 + 4 * t ^ 2 = q ^ 2 ∧
      q ^ 2 ≤ s ^ 4 + 3 * t ^ 4 := by
  have hu : 0 < s ^ 2 + 3 * t ^ 2 := by positivity
  have hm0 : m ≠ 0 := by omega
  have hv : 0 < s ^ 2 - t ^ 2 := by
    exact pos_of_mul_pos_left (he.symm ▸ sq_pos_of_ne_zero hm0) hu.le
  have hd : IsCoprime (s ^ 2 - t ^ 2) (t ^ 2) := by
    have hs : IsCoprime (s ^ 2) (t ^ 2) := by
      apply IsCoprime.mono _ _ h.of_mul_right_right
      · exact pow_dvd_pow s (by decide : 2 ≤ 4)
      · exact pow_dvd_pow t (by decide : 2 ≤ 4)
    rw [sub_eq_add_neg, ← neg_one_mul (t ^ 2)]
    exact hs.add_mul_right_left _
  have h2 : IsCoprime (s ^ 2 - t ^ 2) 2 := by
    have ho : IsCoprime m 2 := Int.isCoprime_two_right.mpr ⟨m / 2, by omega⟩
    have hp : IsCoprime (m ^ 2) 2 := ho.pow_left
    rw [← he] at hp
    exact hp.of_mul_left_left
  have hc : IsCoprime (s ^ 2 - t ^ 2) (s ^ 2 + 3 * t ^ 2) := by
    rw [show s ^ 2 + 3 * t ^ 2 = (s ^ 2 - t ^ 2) * 1 + 4 * t ^ 2 by ring,
      show (4 : ℤ) = 2 * 2 by rfl]
    exact ((h2.mul_right h2).mul_right hd).mul_add_left_right 1
  obtain ⟨r, hr⟩ := squareFactor hc hv he
  obtain ⟨q, hq⟩ := squareFactor hc.symm hu ((mul_comm _ _).trans he)
  refine ⟨r, q, ?_, by linarith, by linarith, ?_⟩
  · intro hr0
    simp [hr0] at hr
    omega
  · nlinarith only [hq, Int.le_self_sq (s ^ 2), Int.le_self_sq (t ^ 2)]

-- Parametrize (A, 2D, C), then split the difference of squares giving 12k⁴.
private lemma descendOdd {A D B C : ℤ} (hp : IsCoprime A D) (ho : A % 2 = 1)
    (hd : D ≠ 0) (hb : A ^ 2 + D ^ 2 = B ^ 2) (hc : A ^ 2 + 4 * D ^ 2 = C ^ 2)
    (hb0 : 0 < B) (hc0 : 0 < C) :
    ∃ r t s q : ℤ, r ≠ 0 ∧ t ≠ 0 ∧ r ^ 2 + t ^ 2 = s ^ 2 ∧
      r ^ 2 + 4 * t ^ 2 = q ^ 2 ∧ q ^ 2 < C ^ 2 := by
  have h2 : IsCoprime A 2 := Int.isCoprime_two_right.mpr ⟨A / 2, by omega⟩
  have ht : PythagoreanTriple A (2 * D) C := by
    unfold PythagoreanTriple
    linear_combination hc
  obtain ⟨u, v, hau, hdv, -, huv, hor, -⟩ := ht.coprime_classification'
    (Int.isCoprime_iff_gcd_eq_one.mp (h2.mul_right hp)) ho hc0
  obtain ⟨m, k, hmk, hm, ha', hd'⟩ : ∃ m k : ℤ, IsCoprime m k ∧ m % 2 = 1 ∧
      A ^ 2 = (m ^ 2 - 4 * k ^ 2) ^ 2 ∧ D = 2 * m * k := by
    have huv' := Int.isCoprime_iff_gcd_eq_one.mpr huv
    rcases hor with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hu
      exact ⟨v, k, huv'.symm.of_mul_right_right, hv, by rw [hau]; ring, by linarith⟩
    · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hv
      exact ⟨u, k, huv'.of_mul_right_right, hu, by rw [hau]; ring, by linarith⟩
  have hk : k ≠ 0 := by intro hk; simp [hk] at hd'; contradiction
  have he : B ^ 2 = (m ^ 2 - 2 * k ^ 2) ^ 2 + 12 * k ^ 4 := by
    rw [← hb, ha', hd']; ring
  have hpar : (B + (m ^ 2 - 2 * k ^ 2)) % 2 = 0 := by
    have em : m ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hm]; decide
    have eb : B ^ 2 % 2 = 1 := by
      rw [he, Int.add_emod, sq (m ^ 2 - 2 * k ^ 2), Int.mul_emod,
        show (m ^ 2 - 2 * k ^ 2) % 2 = 1 by omega]
      omega
    rw [sq, Int.mul_emod] at eb
    by_contra hh
    rw [show B % 2 = 0 by omega] at eb
    contradiction
  obtain ⟨x, hx⟩ := Int.dvd_of_emod_eq_zero hpar
  let y := B - x
  have hl : x - y = m ^ 2 - 2 * k ^ 2 := by unfold y; omega
  have he' : x * y = 3 * k ^ 4 := by
    unfold y
    apply (mul_right_inj' (by decide : (4 : ℤ) ≠ 0)).mp
    linear_combination he + (m ^ 2 - 2 * k ^ 2 + 2 * x - B) * hx
  have hpos : 0 < x * y := he'.symm ▸ by positivity
  have hsum : B = x + y := by unfold y; ring
  obtain ⟨hx0, hy0⟩ : 0 < x ∧ 0 < y := (mul_pos_iff.mp hpos).resolve_right (by omega)
  have hxy := coprimeFactors hmk he' hl
  obtain ⟨s, t, hs, ht', hk'⟩ := orderedFactors hxy hx0 hy0 he' hl hm
  rw [hs, ht'] at hxy hl hsum
  have ht0 : t ≠ 0 := by intro h0; simp [h0] at ht'; omega
  have hprod : (s ^ 2 - t ^ 2) * (s ^ 2 + 3 * t ^ 2) = m ^ 2 := by
    linear_combination hl - 2 * hk'
  obtain ⟨r, q, hr, he1, he2, hle⟩ := smallerSquares hxy ht0 hm hprod
  exact ⟨r, t, s, q, hr, ht0, he1, he2,
    by nlinarith only [hle, hsum, hb, hc, sq_pos_of_ne_zero hd, Int.le_self_sq B]⟩

private lemma descend {A D B C : ℤ} (ha : A ≠ 0) (hd : D ≠ 0)
    (hb : A ^ 2 + D ^ 2 = B ^ 2) (hc : A ^ 2 + 4 * D ^ 2 = C ^ 2) :
    ∃ r t s q : ℤ, r ≠ 0 ∧ t ≠ 0 ∧ r ^ 2 + t ^ 2 = s ^ 2 ∧
      r ^ 2 + 4 * t ^ 2 = q ^ 2 ∧ q ^ 2 < C ^ 2 := by
  have hlt : B ^ 2 < C ^ 2 := by nlinarith [sq_pos_of_ne_zero hd]
  rcases Int.emod_two_eq_zero_or_one A with he | ho
  · obtain ⟨a, rfl⟩ := Int.dvd_of_emod_eq_zero he
    have hdv : 2 ∣ C := by
      rw [← Int.pow_dvd_pow_iff two_ne_zero, ← hc]
      exact ⟨a ^ 2 + D ^ 2, by ring⟩
    obtain ⟨c, rfl⟩ := hdv
    exact ⟨D, a, c, B, hd, right_ne_zero_of_mul ha, by linarith, by linarith, hlt⟩
  by_cases hp : IsCoprime A D
  · have hb0 : B ≠ 0 := by intro e; nlinarith [sq_pos_of_ne_zero hd]
    have hc0 : C ≠ 0 := by intro e; nlinarith
    rw [← sq_abs C]
    exact descendOdd hp ho hd (by rw [sq_abs, hb]) (by rw [sq_abs, hc])
      (abs_pos.mpr hb0) (abs_pos.mpr hc0)
  obtain ⟨g, a, d, hg, had, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left D ha)
  have hg1 : 1 < (g : ℤ) := by
    have hn : g ≠ 1 := by
      intro he
      apply hp
      simpa [he] using Int.isCoprime_iff_gcd_eq_one.mpr had
    omega
  have gb : (g : ℤ) ∣ B := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← hb]
    exact ⟨a ^ 2 + d ^ 2, by ring⟩
  have gc : (g : ℤ) ∣ C := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← hc]
    exact ⟨a ^ 2 + 4 * d ^ 2, by ring⟩
  obtain ⟨b, rfl⟩ := gb
  obtain ⟨c, rfl⟩ := gc
  have hn : (g : ℤ) ^ 2 ≠ 0 := by positivity
  refine ⟨a, d, b, c, left_ne_zero_of_mul ha, left_ne_zero_of_mul hd, ?_, ?_, ?_⟩
  · apply (mul_right_inj' hn).mp
    linear_combination hb
  · apply (mul_right_inj' hn).mp
    linear_combination hc
  · have hcn : c ≠ 0 := by intro e; rw [e, mul_zero] at hlt; nlinarith
    rw [mul_pow]
    exact lt_mul_of_one_lt_left (sq_pos_of_ne_zero hcn) (by nlinarith)

/-- No nonzero integer legs A,D give right triangles with both (A,D) and (A,2D). -/
theorem no_pair {A D B C : ℤ} (ha : A ≠ 0) (hd : D ≠ 0) (hb : A ^ 2 + D ^ 2 = B ^ 2)
    (hc : A ^ 2 + 4 * D ^ 2 = C ^ 2) : False := by
  suffices ∀ n : ℕ, ∀ a d b c : ℤ, a ≠ 0 → d ≠ 0 → a ^ 2 + d ^ 2 = b ^ 2 →
      a ^ 2 + 4 * d ^ 2 = c ^ 2 → c ^ 2 ≤ n → False by
    exact this (C ^ 2).toNat A D B C ha hd hb hc (by omega)
  intro n
  induction n with
  | zero =>
    intro a d b c _ hd' _ hc' hle
    norm_num at hle
    nlinarith [sq_pos_of_ne_zero hd']
  | succ n ih =>
    intro a d b c ha' hd' hb' hc' hle
    obtain ⟨r, t, s, q, hr, ht, hs, hq, hlt⟩ := descend ha' hd' hb' hc'
    exact ih r t s q hr ht hs hq (by omega)

end TLMC.P00000000091
