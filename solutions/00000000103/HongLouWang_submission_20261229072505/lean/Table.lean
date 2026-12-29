module

public import Grid
public import Digits

@[expose] public section

/-! Encoding a finite function table by one ternary and two binary markers. -/

namespace TLMC.P00000000103

/-- A marked column carries both the input row `i` and the output row `j`. -/
def Entry (B s t u i j : ℕ) : Prop :=
  2 ^ j ≤ B ∧ ∃ b : ℕ, (∃ k : ℕ, b = 3 ^ k) ∧ Bit 3 s b ∧
    (∃ z, Cell (2 ^ i) b z ∧ Bit 2 t z) ∧ (∃ z, Cell (2 ^ j) b z ∧ Bit 2 u z)

private theorem markPlaces {p : ℕ} (hp : Nat.Prime p) (a : ℕ → ℕ) (n : ℕ) :
    ∃ s : ℕ, ∀ b : ℕ, (∃ k : ℕ, b = p ^ k) → (Bit p s b ↔ ∃ i, i ≤ n ∧ a i = b) := by
  obtain ⟨s, hs⟩ := bits hp _ ((Set.finite_Iic n).image a)
  exact ⟨s, fun b ⟨k, hk⟩ ↦ hk.symm ▸ hs k⟩

private theorem cellPower {a b z : ℕ} (h : Cell a b z) : ∃ k : ℕ, z = 2 ^ k :=
  h.elim fun _ hx ↦ hx.2.1

private theorem markRows {N n : ℕ} {g : ℕ → ℕ} (hg : ∀ c, ∃ k : ℕ, g c = 3 ^ k)
    (hinj : ∀ i i' c c' z z' : ℕ, i ≤ N → i' ≤ N →
      Cell (2 ^ i) (g c) z → Cell (2 ^ i') (g c') z' → z = z' → i = i' ∧ c = c')
    (r : ℕ → ℕ) (hr : ∀ c, c ≤ n → r c ≤ N) :
    ∃ t : ℕ, ∀ c i : ℕ, c ≤ n → i ≤ N →
      ((∃ z, Cell (2 ^ i) (g c) z ∧ Bit 2 t z) ↔ i = r c) := by
  have hplace (c : ℕ) : ∃ z, Cell (2 ^ (r c)) (g c) z := by
    obtain ⟨k, hk⟩ := hg c
    exact hk.symm ▸ cell_exists (r c) k
  choose a ha using hplace
  obtain ⟨t, ht⟩ := markPlaces Nat.prime_two a n
  refine ⟨t, fun c i hc hi ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz, hbit⟩
    obtain ⟨d, hd, he⟩ := (ht z (cellPower hz)).mp hbit
    obtain ⟨hir, rfl⟩ := hinj i (r d) c d z (a d) hi (hr d hd) hz (ha d) he.symm
    exact hir
  · rintro rfl
    exact ⟨a c, ha c, (ht (a c) (cellPower (ha c))).mpr ⟨c, hc, rfl⟩⟩

/-- The first `n + 1` values of any function have a table with no spurious output rows. -/
theorem table (f : ℕ → ℕ) (n : ℕ) :
    ∃ B s t u : ℕ, ∀ i j : ℕ, i ≤ n → (Entry B s t u i j ↔ j = f i) := by
  obtain ⟨m, hm⟩ := ((Set.finite_Iic n).image f).bddAbove
  let N := max n m
  have hin (i : ℕ) (hi : i ≤ n) : i ≤ N := hi.trans (le_max_left n m)
  have hout (i : ℕ) (hi : i ≤ n) : f i ≤ N :=
    (hm (show f i ∈ f '' Set.Iic n from ⟨i, hi, rfl⟩)).trans (le_max_right n m)
  obtain ⟨g, hg, hinj⟩ := grid N
  obtain ⟨s, hs⟩ := markPlaces Nat.prime_three g n
  obtain ⟨t, ht⟩ := markRows hg hinj (fun i ↦ i) hin
  obtain ⟨u, hu⟩ := markRows hg hinj f hout
  refine ⟨2 ^ N, s, t, u, fun i j hi ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hj, b, hb, hbit, hinput, houtput⟩
    obtain ⟨c, hc, rfl⟩ := (hs b hb).mp hbit
    have hic : i = c := (ht c i hc (hin i hi)).mp hinput
    have hjN : j ≤ N := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hj
    exact ((hu c j hc hjN).mp houtput).trans (congrArg f hic.symm)
  · rintro rfl
    exact ⟨Nat.pow_le_pow_right (by decide) (hout i hi), g i, hg i,
      (hs (g i) (hg i)).mpr ⟨i, hi, rfl⟩, (ht i i hi (hin i hi)).mpr rfl,
      (hu i (f i) hi (hout i hi)).mpr rfl⟩

end TLMC.P00000000103
