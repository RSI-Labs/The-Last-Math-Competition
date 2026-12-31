import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace TLMC.P00000000163

open Equiv Equiv.Perm Finset

/-! ### Finite permutation orbits (`orbitFinset`, `orbitsFinset`, `numOrbits`) -/

noncomputable section

def orbitFinset {α : Type*} [Fintype α] (π : Perm α) (x : α) : Finset α :=
  letI := Classical.decPred (fun y => π.SameCycle x y)
  univ.filter (fun y => π.SameCycle x y)

def orbitsFinset {α : Type*} [Fintype α] [DecidableEq α] (π : Perm α) : Finset (Finset α) :=
  univ.image (orbitFinset π)

def numOrbits {α : Type*} [Fintype α] [DecidableEq α] (π : Perm α) : ℕ :=
  (orbitsFinset π).card

@[simp]
lemma mem_orbitFinset {α : Type*} [Fintype α] (π : Perm α) (x y : α) :
    y ∈ orbitFinset π x ↔ π.SameCycle x y := by
  classical
  simp [orbitFinset]

lemma self_mem_orbitFinset {α : Type*} [Fintype α] (π : Perm α) (x : α) :
    x ∈ orbitFinset π x :=
  (mem_orbitFinset π x x).mpr (SameCycle.refl π x)

lemma orbitFinset_eq_iff {α : Type*} [Fintype α] (π : Perm α) (x y : α) :
    orbitFinset π x = orbitFinset π y ↔ π.SameCycle x y := by
  constructor
  · intro h
    have hy : y ∈ orbitFinset π x := h ▸ self_mem_orbitFinset π y
    exact (mem_orbitFinset π x y).mp hy
  · intro hxy
    ext z
    simp only [mem_orbitFinset]
    exact ⟨fun hxz => hxy.symm.trans hxz, fun hyz => hxy.trans hyz⟩

lemma orbitFinset_disjoint {α : Type*} [Fintype α] [DecidableEq α] (π : Perm α) {x y : α}
    (h : ¬ π.SameCycle x y) : Disjoint (orbitFinset π x) (orbitFinset π y) := by
  rw [disjoint_left]
  intro z hzx hzy
  rw [mem_orbitFinset] at hzx hzy
  exact h (hzx.trans hzy.symm)

lemma sum_card_orbitsFinset {α : Type*} [Fintype α] [DecidableEq α] (π : Perm α) :
    ∑ O ∈ orbitsFinset π, O.card = Fintype.card α := by
  have hunion : (orbitsFinset π).biUnion id = univ := by
    ext x
    simp only [mem_biUnion, id_eq, mem_univ, iff_true, orbitsFinset, mem_image, true_and]
    exact ⟨orbitFinset π x, ⟨x, rfl⟩, self_mem_orbitFinset π x⟩
  have hdisj : Set.PairwiseDisjoint (↑(orbitsFinset π) : Set (Finset α)) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    simp only [mem_coe, orbitsFinset, mem_image, mem_univ, true_and] at hO₁ hO₂
    rcases hO₁ with ⟨x, rfl⟩
    rcases hO₂ with ⟨y, rfl⟩
    exact orbitFinset_disjoint π fun hsc => hne ((orbitFinset_eq_iff π x y).mpr hsc)
  have hcard := card_biUnion hdisj
  rw [hunion, card_univ] at hcard
  exact hcard.symm

lemma numOrbits_eq_zero_iff {α : Type*} [Fintype α] [DecidableEq α] (π : Perm α) :
    numOrbits π = 0 ↔ IsEmpty α := by
  simp [numOrbits, orbitsFinset, univ_eq_empty_iff]

lemma zpow_permCongr_apply {α β : Type*} (e : α ≃ β) (π : Perm α) (k : ℤ) (x : α) :
    ((e.permCongr π) ^ k) (e x) = e ((π ^ k) x) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : (n : ℤ) + 1 = 1 + (n : ℤ) := add_comm _ _
    rw [h1, zpow_add, zpow_one, Perm.mul_apply, ih, Equiv.permCongr_apply, e.symm_apply_apply,
        zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    have h1 : -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) := by omega
    rw [h1, zpow_add, zpow_neg_one, Perm.mul_apply, ih, zpow_add, zpow_neg_one, Perm.mul_apply]
    have hinv : (e.permCongr π)⁻¹ = e.permCongr π⁻¹ := by
      ext z; simp [Equiv.permCongr_def]
    rw [hinv, Equiv.permCongr_apply, e.symm_apply_apply]

lemma zpow_of_fixed {α : Type*} {π : Perm α} {d : α} (hd : π d = d) (k : ℤ) :
    (π ^ k) d = d := by
  have hd_inv : π⁻¹ d = d := π.injective (by simp [hd])
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    have h1 : (n : ℤ) + 1 = 1 + (n : ℤ) := add_comm _ _
    rw [h1, zpow_add, zpow_one, Perm.mul_apply, ih, hd]
  | pred n ih =>
    have h1 : -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) := by omega
    rw [h1, zpow_add, zpow_neg_one, Perm.mul_apply, ih, hd_inv]

lemma sameCycle_permCongr_iff {α β : Type*} (e : α ≃ β) (π : Perm α) (x y : α) :
    (e.permCongr π).SameCycle (e x) (e y) ↔ π.SameCycle x y := by
  constructor
  · rintro ⟨k, hk⟩
    rw [zpow_permCongr_apply] at hk
    exact ⟨k, e.injective hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [zpow_permCongr_apply, hk]⟩

lemma numOrbits_permCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (π : Perm α) :
    numOrbits (e.permCongr π) = numOrbits π := by
  unfold numOrbits orbitsFinset
  have hmap : ∀ x : α, orbitFinset (e.permCongr π) (e x) = (orbitFinset π x).map e.toEmbedding := by
    intro x
    ext y
    simp only [mem_orbitFinset, mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro h
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [← sameCycle_permCongr_iff e π, e.apply_symm_apply]
      exact h
    · rintro ⟨z, hz, rfl⟩
      exact (sameCycle_permCongr_iff e π x z).mpr hz
  refine card_bij (fun O _ => O.map e.symm.toEmbedding) ?_ ?_ ?_
  · intro O hO
    rw [mem_image] at hO ⊢
    rcases hO with ⟨y, _, rfl⟩
    refine ⟨e.symm y, mem_univ _, ?_⟩
    have := hmap (e.symm y)
    rw [e.apply_symm_apply] at this
    rw [this]; ext z; simp
  · intro O₁ _ O₂ _ hEq
    ext y
    have := Finset.ext_iff.mp hEq (e.symm y)
    simpa using this
  · intro O hO
    rw [mem_image] at hO
    rcases hO with ⟨x, _, rfl⟩
    refine ⟨orbitFinset (e.permCongr π) (e x), mem_image.mpr ⟨e x, mem_univ _, rfl⟩, ?_⟩
    rw [hmap x]; ext z; simp

lemma numOrbits_inv {α : Type*} [Fintype α] [DecidableEq α] (π : Perm α) :
    numOrbits π⁻¹ = numOrbits π := by
  have horb : ∀ x : α, orbitFinset π⁻¹ x = orbitFinset π x := by
    intro x; ext y
    simp only [mem_orbitFinset, SameCycle]
    exact ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa using hk⟩, fun ⟨k, hk⟩ => ⟨-k, by simpa using hk⟩⟩
  unfold numOrbits orbitsFinset
  have : orbitFinset π⁻¹ = orbitFinset π := funext horb
  rw [this]

/-! ### Positive natural powers realize `SameCycle` on finite types -/

lemma exists_pos_pow_eq_of_sameCycle {α : Type*} [Fintype α] (π : Perm α) {x y : α}
    (h : π.SameCycle x y) : ∃ k : ℕ, 0 < k ∧ (π ^ k) x = y := by
  have hper : ∃ P : ℕ, 0 < P ∧ (π ^ P) x = x := by
    let f : Fin (Fintype.card α + 1) → α := fun i => (π ^ (i : ℕ)) x
    have hnotinj : ¬ Function.Injective f := by
      intro hinj
      have := Fintype.card_le_of_injective f hinj
      rw [Fintype.card_fin] at this
      omega
    rw [Function.not_injective_iff] at hnotinj
    rcases hnotinj with ⟨i, j, hij, hne⟩
    wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
    · exact this j i hij.symm hne.symm (by omega)
    refine ⟨(j : ℕ) - (i : ℕ), by omega, ?_⟩
    have hj : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := by omega
    have hEq : (π ^ (j : ℕ)) x = (π ^ (i : ℕ)) x := hij.symm
    rw [hj, pow_add, Perm.mul_apply] at hEq
    exact (π ^ (i : ℕ)).injective hEq
  rcases hper with ⟨P, hPpos, hPx⟩
  have hzper : ∀ m : ℕ, (π ^ ((m * P : ℕ) : ℤ)) x = x := by
    intro m
    rw [zpow_natCast]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, add_comm, pow_add, Perm.mul_apply, ih, hPx]
  rcases h with ⟨k, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 0 < k + (m : ℤ) * (P : ℤ) := by
    refine ⟨Int.natAbs k + 1, ?_⟩
    have h1 : (1 : ℤ) ≤ (P : ℤ) := by exact_mod_cast hPpos
    have h2 : -k < ((Int.natAbs k + 1 : ℕ) : ℤ) := by omega
    nlinarith
  let K : ℕ := (k + (m : ℤ) * (P : ℤ)).toNat
  have hKpos : 0 < K := by omega
  have hKeq : (K : ℤ) = k + ((m * P : ℕ) : ℤ) := by
    push_cast; omega
  refine ⟨K, hKpos, ?_⟩
  rw [← zpow_natCast, hKeq, zpow_add, Perm.mul_apply, hzper m]

lemma pow_mod_of_period {α : Type*} (π : Perm α) {x : α} {P : ℕ} (hPx : (π ^ P) x = x) (k : ℕ) :
    (π ^ k) x = (π ^ (k % P)) x := by
  have hq : ∀ q : ℕ, (π ^ (q * P)) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, add_comm, pow_add, Perm.mul_apply, ih, hPx]
  conv_lhs => rw [← Nat.div_add_mod' k P]
  rw [add_comm, pow_add, Perm.mul_apply, hq (k / P)]

/-! ### Cycle splitting and merging under `π * Equiv.swap a b` -/

lemma split_cycle_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    (π : Perm α) {a b : α} (hab : a ≠ b) (hsc : π.SameCycle a b) :
    let π' := π * Equiv.swap a b
    ¬ π'.SameCycle a b ∧
    orbitFinset π a = orbitFinset π' a ∪ orbitFinset π' b ∧
    (∀ x, ¬ π.SameCycle x a → orbitFinset π' x = orbitFinset π x) ∧
    numOrbits π' = numOrbits π + 1 := by
  intro π'
  have hex_ab := exists_pos_pow_eq_of_sameCycle π hsc
  let m := Nat.find hex_ab
  have hm_spec : 0 < m ∧ (π ^ m) a = b := Nat.find_spec hex_ab
  have hm_min : ∀ k < m, 0 < k → (π ^ k) a ≠ b := by
    intro k hk hkpos hEq
    exact Nat.find_min hex_ab hk ⟨hkpos, hEq⟩
  have hmid_ab : ∀ i : ℕ, 1 ≤ i → i < m → (π ^ i) a ≠ a ∧ (π ^ i) a ≠ b := by
    intro i hi1 him
    refine ⟨?_, hm_min i him (by omega)⟩
    intro hEq
    have hrem : (π ^ (m - i)) a = b := by
      have h1 : (π ^ m) a = (π ^ (m - i)) ((π ^ i) a) := by
        rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt him)]
      rw [← hm_spec.2, h1, hEq]
    exact hm_min (m - i) (by omega) (by omega) hrem
  have htrace_b : ∀ i : ℕ, 1 ≤ i → i ≤ m → (π' ^ i) b = (π ^ i) a := by
    intro i hi1 him
    induction i with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp [π']
      · have hk1 : 1 ≤ k := by omega
        have hkm : k < m := by omega
        rw [pow_succ', Perm.mul_apply, ih hk1 (by omega)]
        obtain ⟨hne_a, hne_b⟩ := hmid_ab k hk1 hkm
        have hsw : Equiv.swap a b ((π ^ k) a) = (π ^ k) a :=
          Equiv.swap_apply_of_ne_of_ne hne_a hne_b
        change π (Equiv.swap a b ((π ^ k) a)) = (π ^ (k + 1)) a
        rw [hsw, pow_succ', Perm.mul_apply]
  have hper_b : (π' ^ m) b = b := by
    rw [htrace_b m hm_spec.1 le_rfl, hm_spec.2]
  have horb_b_not_a : a ∉ orbitFinset π' b := by
    rw [mem_orbitFinset]
    intro hsc'
    obtain ⟨k, _, hkeq⟩ := exists_pos_pow_eq_of_sameCycle π' hsc'
    rw [pow_mod_of_period π' hper_b k] at hkeq
    let r := k % m
    have hr_lt : r < m := Nat.mod_lt k hm_spec.1
    by_cases hr0 : r = 0
    · change (π' ^ r) b = a at hkeq
      rw [hr0] at hkeq; simp at hkeq; exact hab hkeq.symm
    · change (π' ^ r) b = a at hkeq
      rw [htrace_b r (by omega) (le_of_lt hr_lt)] at hkeq
      exact (hmid_ab r (by omega) hr_lt).1 hkeq
  have hnot_sc : ¬ π'.SameCycle a b :=
    fun h => horb_b_not_a ((mem_orbitFinset π' b a).mpr h.symm)
  -- Symmetric trace from `a`
  have hex_ba := exists_pos_pow_eq_of_sameCycle π hsc.symm
  let n := Nat.find hex_ba
  have hn_spec : 0 < n ∧ (π ^ n) b = a := Nat.find_spec hex_ba
  have hn_min : ∀ k < n, 0 < k → (π ^ k) b ≠ a := by
    intro k hk hkpos hEq
    exact Nat.find_min hex_ba hk ⟨hkpos, hEq⟩
  have hmid_ba : ∀ j : ℕ, 1 ≤ j → j < n → (π ^ j) b ≠ b ∧ (π ^ j) b ≠ a := by
    intro j hj1 hjn
    refine ⟨?_, hn_min j hjn (by omega)⟩
    intro hEq
    have hrem : (π ^ (n - j)) b = a := by
      have h1 : (π ^ n) b = (π ^ (n - j)) ((π ^ j) b) := by
        rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hjn)]
      rw [← hn_spec.2, h1, hEq]
    exact hn_min (n - j) (by omega) (by omega) hrem
  have htrace_a : ∀ j : ℕ, 1 ≤ j → j ≤ n → (π' ^ j) a = (π ^ j) b := by
    intro j hj1 hjn
    induction j with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp [π']
      · have hk1 : 1 ≤ k := by omega
        have hkn : k < n := by omega
        rw [pow_succ', Perm.mul_apply, ih hk1 (by omega)]
        obtain ⟨hne_b, hne_a⟩ := hmid_ba k hk1 hkn
        have hsw : Equiv.swap a b ((π ^ k) b) = (π ^ k) b :=
          Equiv.swap_apply_of_ne_of_ne hne_a hne_b
        change π (Equiv.swap a b ((π ^ k) b)) = (π ^ (k + 1)) b
        rw [hsw, pow_succ', Perm.mul_apply]
  -- Orbit of `a` under `π` is preserved by `π'`
  have hpres_orb_a : ∀ z : α, z ∈ orbitFinset π a → π' z ∈ orbitFinset π a := by
    intro z hz
    rw [mem_orbitFinset] at hz ⊢
    by_cases hza : z = a
    · subst hza
      simp only [π', Perm.mul_apply, Equiv.swap_apply_left]
      exact hsc.trans ⟨1, by simp⟩
    · by_cases hzb : z = b
      · subst hzb
        simp only [π', Perm.mul_apply, Equiv.swap_apply_right]
        exact ⟨1, by simp⟩
      · have hsw : Equiv.swap a b z = z := Equiv.swap_apply_of_ne_of_ne hza hzb
        simp only [π', Perm.mul_apply, hsw]
        exact hz.trans ⟨1, by simp⟩
  have hpow_in_orb_a : ∀ x ∈ orbitFinset π a, ∀ k : ℕ, (π' ^ k) x ∈ orbitFinset π a := by
    intro x hx k
    induction k with
    | zero => simpa using hx
    | succ k ih => rw [pow_succ', Perm.mul_apply]; exact hpres_orb_a _ ih
  have horb'_sub_a : orbitFinset π' a ⊆ orbitFinset π a := by
    intro z hz
    rw [mem_orbitFinset] at hz
    obtain ⟨k, _, rfl⟩ := exists_pos_pow_eq_of_sameCycle π' hz
    exact hpow_in_orb_a a (self_mem_orbitFinset π a) k
  have horb'_sub_b : orbitFinset π' b ⊆ orbitFinset π a := by
    intro z hz
    rw [mem_orbitFinset] at hz
    obtain ⟨k, _, rfl⟩ := exists_pos_pow_eq_of_sameCycle π' hz
    exact hpow_in_orb_a b ((mem_orbitFinset π a b).mpr hsc) k
  have hper_ab : (π ^ (m + n)) a = a := by
    rw [add_comm, pow_add, Perm.mul_apply, hm_spec.2, hn_spec.2]
  have hunion_eq : orbitFinset π a = orbitFinset π' a ∪ orbitFinset π' b := by
    apply Subset.antisymm
    · intro z hz
      rw [mem_orbitFinset] at hz
      obtain ⟨k, _, rfl⟩ := exists_pos_pow_eq_of_sameCycle π hz
      rw [pow_mod_of_period π hper_ab k, mem_union, mem_orbitFinset, mem_orbitFinset]
      let r := k % (m + n)
      have hlt : r < m + n := Nat.mod_lt k (by omega)
      by_cases hr0 : r = 0
      · left; change π'.SameCycle a ((π ^ r) a); rw [hr0]; simp [SameCycle.rfl]
      · by_cases hrm : r ≤ m
        · right
          change π'.SameCycle b ((π ^ r) a)
          rw [← htrace_b r (by omega) hrm]
          exact ⟨(r : ℤ), by simp⟩
        · left
          change π'.SameCycle a ((π ^ r) a)
          have hsplit : (π ^ r) a = (π ^ (r - m)) b := by
            have h1 : (π ^ r) a = (π ^ (r - m)) ((π ^ m) a) := by
              rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
            rw [h1, hm_spec.2]
          rw [hsplit, ← htrace_a (r - m) (by omega) (by omega)]
          exact ⟨((r - m : ℕ) : ℤ), by simp⟩
    · exact union_subset horb'_sub_a horb'_sub_b
  have hother : ∀ x, ¬ π.SameCycle x a → orbitFinset π' x = orbitFinset π x := by
    intro x hnot
    have hstep_eq : ∀ z, ¬ π.SameCycle z a → π' z = π z := by
      intro z hza
      have hna : z ≠ a := fun h => hza (h ▸ SameCycle.rfl)
      have hnb : z ≠ b := fun h => hza (h ▸ hsc.symm)
      simp [π', Equiv.swap_apply_of_ne_of_ne hna hnb]
    have hpow_eq : ∀ z, ¬ π.SameCycle z a → ∀ k : ℕ, (π' ^ k) z = (π ^ k) z := by
      intro z hza k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply, ih, hstep_eq ((π ^ k) z)]
        · rw [pow_succ', Perm.mul_apply]
        · intro hbad
          exact hza (SameCycle.trans ⟨(k : ℤ), by simp⟩ hbad)
    ext y
    simp only [mem_orbitFinset]
    constructor
    · intro hxy'
      obtain ⟨k, _, rfl⟩ := exists_pos_pow_eq_of_sameCycle π' hxy'
      rw [hpow_eq x hnot k]
      exact ⟨(k : ℤ), by simp⟩
    · intro hxy
      obtain ⟨k, _, rfl⟩ := exists_pos_pow_eq_of_sameCycle π hxy
      rw [← hpow_eq x hnot k]
      exact ⟨(k : ℤ), by simp⟩
  have hnum : numOrbits π' = numOrbits π + 1 := by
    have hO_in : orbitFinset π a ∈ orbitsFinset π :=
      mem_image.mpr ⟨a, mem_univ a, rfl⟩
    have hOa'_in : orbitFinset π' a ∈ orbitsFinset π' :=
      mem_image.mpr ⟨a, mem_univ a, rfl⟩
    have hOb'_in : orbitFinset π' b ∈ orbitsFinset π' :=
      mem_image.mpr ⟨b, mem_univ b, rfl⟩
    have hOa'_ne_Ob' : orbitFinset π' a ≠ orbitFinset π' b :=
      fun hEq => hnot_sc ((orbitFinset_eq_iff π' a b).mp hEq)
    have hOa'_not_er : orbitFinset π' a ∉ (orbitsFinset π).erase (orbitFinset π a) := by
      rw [mem_erase]
      rintro ⟨_, hmem⟩
      rw [orbitsFinset, mem_image] at hmem
      rcases hmem with ⟨x, _, hxEq⟩
      have ha_in_x : a ∈ orbitFinset π x := hxEq ▸ self_mem_orbitFinset π' a
      have hxsc : π.SameCycle x a := (mem_orbitFinset π x a).mp ha_in_x
      have hEq1 : orbitFinset π x = orbitFinset π a := (orbitFinset_eq_iff π x a).mpr hxsc
      have hb_in : b ∈ orbitFinset π' a := by
        rw [← hxEq, hEq1, mem_orbitFinset]; exact hsc
      exact hnot_sc ((mem_orbitFinset π' a b).mp hb_in)
    have hOb'_not_er : orbitFinset π' b ∉ (orbitsFinset π).erase (orbitFinset π a) := by
      rw [mem_erase]
      rintro ⟨_, hmem⟩
      rw [orbitsFinset, mem_image] at hmem
      rcases hmem with ⟨x, _, hxEq⟩
      have hb_in_x : b ∈ orbitFinset π x := hxEq ▸ self_mem_orbitFinset π' b
      have hxsc : π.SameCycle x a := ((mem_orbitFinset π x b).mp hb_in_x).trans hsc.symm
      have hEq1 : orbitFinset π x = orbitFinset π a := (orbitFinset_eq_iff π x a).mpr hxsc
      have ha_in : a ∈ orbitFinset π' b := by
        rw [← hxEq, hEq1]; exact self_mem_orbitFinset π a
      exact horb_b_not_a ha_in
    have horbs_eq : orbitsFinset π' =
        insert (orbitFinset π' a) (insert (orbitFinset π' b)
          ((orbitsFinset π).erase (orbitFinset π a))) := by
      ext O
      simp only [mem_insert, mem_erase]
      constructor
      · intro hO
        rw [orbitsFinset, mem_image] at hO
        rcases hO with ⟨x, _, rfl⟩
        by_cases hxa : π.SameCycle x a
        · have hx_in : x ∈ orbitFinset π a := (mem_orbitFinset π a x).mpr hxa.symm
          rw [hunion_eq, mem_union, mem_orbitFinset, mem_orbitFinset] at hx_in
          rcases hx_in with h1 | h2
          · exact Or.inl ((orbitFinset_eq_iff π' x a).mpr h1.symm)
          · exact Or.inr (Or.inl ((orbitFinset_eq_iff π' x b).mpr h2.symm))
        · right; right
          rw [hother x hxa]
          exact ⟨fun hEq => hxa ((orbitFinset_eq_iff π x a).mp hEq),
            mem_image.mpr ⟨x, mem_univ x, rfl⟩⟩
      · rintro (rfl | rfl | ⟨hneO, hO⟩)
        · exact hOa'_in
        · exact hOb'_in
        · rw [orbitsFinset, mem_image] at hO
          rcases hO with ⟨x, _, rfl⟩
          have hxa : ¬ π.SameCycle x a := fun h => hneO ((orbitFinset_eq_iff π x a).mpr h)
          rw [← hother x hxa]
          exact mem_image.mpr ⟨x, mem_univ x, rfl⟩
    have hnot_ins : orbitFinset π' a ∉
        insert (orbitFinset π' b) ((orbitsFinset π).erase (orbitFinset π a)) := by
      rw [mem_insert]
      rintro (hEq | hmem)
      · exact hOa'_ne_Ob' hEq
      · exact hOa'_not_er hmem
    have hc1 := card_erase_add_one hO_in
    unfold numOrbits at *
    rw [horbs_eq, card_insert_of_notMem hnot_ins, card_insert_of_notMem hOb'_not_er]
    omega
  exact ⟨hnot_sc, hunion_eq, hother, hnum⟩

lemma sameCycle_mul_swap_of_not_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    (π : Perm α) {a b : α} (_hab : a ≠ b) (hnsc : ¬ π.SameCycle a b) :
    (π * Equiv.swap a b).SameCycle a b := by
  let π' := π * Equiv.swap a b
  have hex_aa := exists_pos_pow_eq_of_sameCycle π (SameCycle.refl π a)
  let m := Nat.find hex_aa
  have hm_spec : 0 < m ∧ (π ^ m) a = a := Nat.find_spec hex_aa
  have hm_min : ∀ k < m, 0 < k → (π ^ k) a ≠ a := by
    intro k hk hkpos hEq
    exact Nat.find_min hex_aa hk ⟨hkpos, hEq⟩
  have htrace : ∀ i : ℕ, 1 ≤ i → i ≤ m → (π' ^ i) b = (π ^ i) a := by
    intro i hi1 him
    induction i with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp [π']
      · have hk1 : 1 ≤ k := by omega
        have hkm : k < m := by omega
        rw [pow_succ', Perm.mul_apply, ih hk1 (by omega)]
        have hne_a : (π ^ k) a ≠ a := hm_min k hkm hk1
        have hne_b : (π ^ k) a ≠ b := fun hEq => hnsc ⟨(k : ℤ), by simpa using hEq⟩
        have hsw : Equiv.swap a b ((π ^ k) a) = (π ^ k) a :=
          Equiv.swap_apply_of_ne_of_ne hne_a hne_b
        change π (Equiv.swap a b ((π ^ k) a)) = (π ^ (k + 1)) a
        rw [hsw, pow_succ', Perm.mul_apply]
  have hbm : (π' ^ m) b = a := by
    rw [htrace m hm_spec.1 le_rfl, hm_spec.2]
  exact SameCycle.symm ⟨(m : ℤ), by simpa using hbm⟩

lemma merge_cycle_of_not_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    (π : Perm α) {a b : α} (hab : a ≠ b) (hnsc : ¬ π.SameCycle a b) :
    let π' := π * Equiv.swap a b
    π'.SameCycle a b ∧
    orbitFinset π' a = orbitFinset π a ∪ orbitFinset π b ∧
    (∀ x, ¬ π.SameCycle x a → ¬ π.SameCycle x b → orbitFinset π' x = orbitFinset π x) ∧
    numOrbits π' + 1 = numOrbits π := by
  intro π'
  have hsc' : π'.SameCycle a b := sameCycle_mul_swap_of_not_sameCycle π hab hnsc
  have hback : π' * Equiv.swap a b = π := by
    ext x; simp [π']
  obtain ⟨_, hunion, hother, hnum⟩ := split_cycle_of_sameCycle π' hab hsc'
  rw [hback] at hunion hother hnum
  refine ⟨hsc', hunion, ?_, hnum.symm⟩
  intro x hxa hxb
  refine (hother x ?_).symm
  intro hx'
  have hx_in : x ∈ orbitFinset π' a := (mem_orbitFinset π' a x).mpr hx'.symm
  rw [hunion, mem_union, mem_orbitFinset, mem_orbitFinset] at hx_in
  rcases hx_in with h1 | h2
  · exact hxa h1.symm
  · exact hxb h2.symm

/-! ### Removing a fixed point and splicing an arbitrary element `splice π d` -/

def dropFixed {α : Type*} (π : Perm α) (d : α) (hd : π d = d) :
    Perm {x : α // x ≠ d} :=
  π.subtypePerm fun _ =>
    not_congr ⟨fun h => π.injective (h.trans hd.symm), fun h => h ▸ hd⟩

lemma zpow_dropFixed_val {α : Type*} (π : Perm α) (d : α) (hd : π d = d)
    (k : ℤ) (x : {z : α // z ≠ d}) :
    (((dropFixed π d hd) ^ k) x).1 = (π ^ k) x.1 := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    have h1 : (n : ℤ) + 1 = 1 + (n : ℤ) := add_comm _ _
    rw [h1, zpow_add, zpow_one, Perm.mul_apply, zpow_add, zpow_one, Perm.mul_apply]
    change π (((dropFixed π d hd ^ (n : ℤ)) x).1) = _
    rw [ih]
  | pred n ih =>
    have h1 : -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) := by omega
    rw [h1, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_add, zpow_neg_one, Perm.mul_apply]
    change π⁻¹ (((dropFixed π d hd ^ (-(n : ℤ))) x).1) = _
    rw [ih]

lemma sameCycle_dropFixed_iff {α : Type*} (π : Perm α) (d : α) (hd : π d = d)
    (x y : {z : α // z ≠ d}) :
    (dropFixed π d hd).SameCycle x y ↔ π.SameCycle x.1 y.1 := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← zpow_dropFixed_val π d hd k x, hk]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Subtype.ext (by rw [zpow_dropFixed_val π d hd k x, hk])⟩

lemma numOrbits_dropFixed {α : Type*} [Fintype α] [DecidableEq α]
    (π : Perm α) (d : α) (hd : π d = d) :
    numOrbits (dropFixed π d hd) + 1 = numOrbits π := by
  let π₀ := dropFixed π d hd
  have hd_orb : orbitFinset π d = {d} := by
    ext y
    simp only [mem_orbitFinset, mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩; exact zpow_of_fixed hd k
    · rintro rfl; exact SameCycle.rfl
  have hd_in : ({d} : Finset α) ∈ orbitsFinset π := by
    rw [← hd_orb]
    exact mem_image.mpr ⟨d, mem_univ d, rfl⟩
  have hbij : numOrbits π₀ = ((orbitsFinset π).erase {d}).card := by
    unfold numOrbits
    refine card_bij (fun O _ => O.map (Function.Embedding.subtype _)) ?_ ?_ ?_
    · intro O hO
      rw [orbitsFinset, mem_image] at hO
      rcases hO with ⟨x, _, rfl⟩
      have horb_map : (orbitFinset π₀ x).map (Function.Embedding.subtype _) = orbitFinset π x.1 := by
        ext z
        simp only [mem_map, Function.Embedding.coe_subtype, mem_orbitFinset]
        constructor
        · rintro ⟨y, hxy, rfl⟩
          exact (sameCycle_dropFixed_iff π d hd x y).mp hxy
        · intro hxz
          have hzd : z ≠ d := by
            intro hEq; subst hEq
            have : x.1 ∈ orbitFinset π z := (mem_orbitFinset π z x.1).mpr hxz.symm
            rw [hd_orb, mem_singleton] at this
            exact x.2 this
          exact ⟨⟨z, hzd⟩, (sameCycle_dropFixed_iff π d hd x ⟨z, hzd⟩).mpr hxz, rfl⟩
      rw [horb_map, mem_erase]
      refine ⟨?_, mem_image.mpr ⟨x.1, mem_univ _, rfl⟩⟩
      intro hEq
      have : x.1 ∈ ({d} : Finset α) := hEq ▸ self_mem_orbitFinset π x.1
      exact x.2 (mem_singleton.mp this)
    · intro O₁ _ O₂ _ hEq
      ext x
      have h1 := Finset.ext_iff.mp hEq x.1
      simp only [mem_map, Function.Embedding.coe_subtype, Subtype.exists] at h1
      constructor
      · intro hx
        obtain ⟨y, hy, hyin, hyEq⟩ := h1.mp ⟨x.1, x.2, hx, rfl⟩
        have hxy : (⟨y, hy⟩ : {z : α // z ≠ d}) = x := Subtype.ext hyEq
        rwa [← hxy]
      · intro hx
        obtain ⟨y, hy, hyin, hyEq⟩ := h1.mpr ⟨x.1, x.2, hx, rfl⟩
        have hxy : (⟨y, hy⟩ : {z : α // z ≠ d}) = x := Subtype.ext hyEq
        rwa [← hxy]
    · intro O hO
      rcases mem_erase.mp hO with ⟨hne, hOim⟩
      rw [orbitsFinset, mem_image] at hOim
      rcases hOim with ⟨z, _, rfl⟩
      have hzd : z ≠ d := fun h => hne (h ▸ hd_orb)
      let x : {y : α // y ≠ d} := ⟨z, hzd⟩
      refine ⟨orbitFinset π₀ x, mem_image.mpr ⟨x, mem_univ x, rfl⟩, ?_⟩
      ext w
      simp only [mem_map, Function.Embedding.coe_subtype, mem_orbitFinset]
      constructor
      · rintro ⟨y, hxy, rfl⟩
        exact (sameCycle_dropFixed_iff π d hd x y).mp hxy
      · intro hzw
        have hwd : w ≠ d := by
          intro hEq; subst hEq
          have : z ∈ orbitFinset π w := (mem_orbitFinset π w z).mpr hzw.symm
          rw [hd_orb, mem_singleton] at this
          exact hzd this
        exact ⟨⟨w, hwd⟩, (sameCycle_dropFixed_iff π d hd x ⟨w, hwd⟩).mpr hzw, rfl⟩
  rw [hbij]
  exact card_erase_add_one hd_in

/-- Splicing `d` out of `π : Perm α` produces `splice π d : Perm {x : α // x ≠ d}` mapping
`π⁻¹ d ↦ π d` (when `π d ≠ d`) and `x ↦ π x` otherwise. -/
def splice {α : Type*} [DecidableEq α] (π : Perm α) (d : α) :
    Perm {x : α // x ≠ d} :=
  dropFixed (π * Equiv.swap d (π⁻¹ d)) d (by simp)

lemma splice_apply_val {α : Type*} [DecidableEq α] (π : Perm α) (d : α)
    (x : {z : α // z ≠ d}) :
    (splice π d x).1 = if π x.1 = d then π d else π x.1 := by
  change (π * Equiv.swap d (π⁻¹ d)) x.1 = _
  simp only [Perm.mul_apply]
  by_cases h : π x.1 = d
  · simp only [h, ↓reduceIte]
    have hx : x.1 = π⁻¹ d := π.injective (by simp [h])
    rw [hx, Equiv.swap_apply_right]
  · simp only [h, ↓reduceIte]
    have hx2 : x.1 ≠ π⁻¹ d := fun hEq => h (by rw [hEq]; simp)
    rw [Equiv.swap_apply_of_ne_of_ne x.2 hx2]

lemma sameCycle_splice_iff {α : Type*} [Fintype α] [DecidableEq α]
    (π : Perm α) (d : α) (x y : {z : α // z ≠ d}) :
    (splice π d).SameCycle x y ↔ π.SameCycle x.1 y.1 := by
  unfold splice
  rw [sameCycle_dropFixed_iff]
  by_cases hd : π d = d
  · have hinv : π⁻¹ d = d := π.injective (by simp [hd])
    have hmul1 : π * Equiv.swap d (π⁻¹ d) = π := by ext z; simp [hinv]
    rw [hmul1]
  · have hne : d ≠ π⁻¹ d := fun h => hd (by nth_rw 1 [h]; simp)
    have hsc : π.SameCycle d (π⁻¹ d) := ⟨-1, by simp⟩
    obtain ⟨hnot_sc, hunion, hother, _⟩ := split_cycle_of_sameCycle π hne hsc
    let π' := π * Equiv.swap d (π⁻¹ d)
    have hfix : π' d = d := by simp [π']
    have hd_orb' : orbitFinset π' d = {d} := by
      ext z; simp only [mem_orbitFinset, mem_singleton]
      exact ⟨fun ⟨k, hk⟩ => hk ▸ zpow_of_fixed hfix k, fun h => h ▸ SameCycle.rfl⟩
    have horb_inv : orbitFinset π' (π⁻¹ d) = (orbitFinset π d).erase d := by
      ext z
      have hu := Finset.ext_iff.mp hunion z
      rw [mem_union, hd_orb', mem_singleton] at hu
      rw [mem_erase]
      constructor
      · intro hz
        refine ⟨?_, hu.mpr (Or.inr hz)⟩
        intro hEq
        rw [hEq] at hz
        exact hnot_sc ((mem_orbitFinset π' (π⁻¹ d) d).mp hz).symm
      · rintro ⟨hzd, hzin⟩
        rcases hu.mp hzin with rfl | hz'
        · exact False.elim (hzd rfl)
        · exact hz'
    by_cases hxd : π.SameCycle x.1 d
    · constructor
      · intro hxy'
        have hx_in : x.1 ∈ orbitFinset π d := (mem_orbitFinset π d x.1).mpr hxd.symm
        have hx_in' : x.1 ∈ orbitFinset π' (π⁻¹ d) := by
          rw [horb_inv, mem_erase]; exact ⟨x.2, hx_in⟩
        have hy_in' : y.1 ∈ orbitFinset π' (π⁻¹ d) := by
          rw [mem_orbitFinset] at hx_in' ⊢
          exact hx_in'.trans hxy'
        rw [horb_inv, mem_erase, mem_orbitFinset] at hy_in'
        exact hxd.trans hy_in'.2
      · intro hxy
        have hx_in' : x.1 ∈ orbitFinset π' (π⁻¹ d) := by
          rw [horb_inv, mem_erase, mem_orbitFinset]; exact ⟨x.2, hxd.symm⟩
        have hy_in' : y.1 ∈ orbitFinset π' (π⁻¹ d) := by
          rw [horb_inv, mem_erase, mem_orbitFinset]; exact ⟨y.2, hxd.symm.trans hxy⟩
        rw [mem_orbitFinset] at hx_in' hy_in'
        exact hx_in'.symm.trans hy_in'
    · have hEq : orbitFinset π' x.1 = orbitFinset π x.1 := hother x.1 hxd
      change π'.SameCycle x.1 y.1 ↔ _
      rw [← mem_orbitFinset π' x.1 y.1, hEq, mem_orbitFinset]

lemma numOrbits_splice {α : Type*} [Fintype α] [DecidableEq α] (π : Perm α) (d : α) :
    numOrbits (splice π d) = if π d = d then numOrbits π - 1 else numOrbits π := by
  unfold splice
  have hdrop := numOrbits_dropFixed (π * Equiv.swap d (π⁻¹ d)) d (by simp)
  by_cases hd : π d = d
  · simp only [hd, ↓reduceIte]
    have hinv : π⁻¹ d = d := π.injective (by simp [hd])
    have hmul1 : π * Equiv.swap d (π⁻¹ d) = π := by ext z; simp [hinv]
    have hdrop' : numOrbits (dropFixed π d hd) + 1 = numOrbits π := numOrbits_dropFixed π d hd
    have hcongr : dropFixed (π * Equiv.swap d (π⁻¹ d)) d (by simp) = dropFixed π d hd := by
      ext z; change (π * Equiv.swap d (π⁻¹ d)) z.1 = π z.1; rw [hmul1]
    rw [hcongr]; omega
  · simp only [hd, ↓reduceIte]
    have hne : d ≠ π⁻¹ d := fun h => hd (by nth_rw 1 [h]; simp)
    have hsc : π.SameCycle d (π⁻¹ d) := ⟨-1, by simp⟩
    have hsplit := (split_cycle_of_sameCycle π hne hsc).2.2.2
    omega

/-- Splicing an ordered pair of distinct elements `d₀ ≠ d₁` out of `π : Perm α`, yielding a
permutation on `{x : α // x ≠ d₀ ∧ x ≠ d₁}`. -/
def splicePair {α : Type*} [DecidableEq α] (π : Perm α) {d₀ d₁ : α} (hne : d₀ ≠ d₁) :
    Perm {x : α // x ≠ d₀ ∧ x ≠ d₁} :=
  let d₁' : {x : α // x ≠ d₀} := ⟨d₁, hne.symm⟩
  let eSub : {y : {x : α // x ≠ d₀} // y ≠ d₁'} ≃ {x : α // x ≠ d₀ ∧ x ≠ d₁} :=
    { toFun := fun y => ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  eSub.permCongr (splice (splice π d₀) d₁')

lemma splicePair_apply_val {α : Type*} [DecidableEq α] (π : Perm α) {d₀ d₁ : α} (hne : d₀ ≠ d₁)
    (x : {z : α // z ≠ d₀ ∧ z ≠ d₁}) :
    (splicePair π hne x).1 =
      let y := if π x.1 = d₀ then π d₀ else π x.1
      if y = d₁ then (if π d₁ = d₀ then π d₀ else π d₁) else y := by
  let d₁' : {x : α // x ≠ d₀} := ⟨d₁, hne.symm⟩
  let x' : {y : {x : α // x ≠ d₀} // y ≠ d₁'} :=
    ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
  change ((splice (splice π d₀) d₁') x').1.1 = _
  have h1 := congrArg Subtype.val (splice_apply_val (splice π d₀) d₁' x')
  have h2 := splice_apply_val π d₀ x'.1
  have h3 := splice_apply_val π d₀ d₁'
  rw [h1]
  dsimp only
  by_cases hy : (splice π d₀) x'.1 = d₁'
  · have hval : ((splice π d₀) x'.1).1 = d₁ := congrArg Subtype.val hy
    rw [h2] at hval
    dsimp only [x', d₁'] at hy hval h2 h3 ⊢
    simp only [hy, ↓reduceIte, h3, hval]
  · have hval : ((splice π d₀) x'.1).1 ≠ d₁ := fun h => hy (Subtype.ext h)
    rw [h2] at hval
    dsimp only [x', d₁'] at hy hval h2 h3 ⊢
    simp only [hy, ↓reduceIte, h2, hval]

lemma sameCycle_splicePair_iff {α : Type*} [Fintype α] [DecidableEq α]
    (π : Perm α) {d₀ d₁ : α} (hne : d₀ ≠ d₁) (x y : {z : α // z ≠ d₀ ∧ z ≠ d₁}) :
    (splicePair π hne).SameCycle x y ↔ π.SameCycle x.1 y.1 := by
  let d₁' : {x : α // x ≠ d₀} := ⟨d₁, hne.symm⟩
  let eSub : {y : {x : α // x ≠ d₀} // y ≠ d₁'} ≃ {x : α // x ≠ d₀ ∧ x ≠ d₁} :=
    { toFun := fun y => ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hx : x = eSub (eSub.symm x) := rfl
  have hy : y = eSub (eSub.symm y) := rfl
  unfold splicePair
  nth_rw 1 [hx, hy]
  rw [sameCycle_permCongr_iff, sameCycle_splice_iff, sameCycle_splice_iff]
  rfl

lemma numOrbits_splicePair {α : Type*} [Fintype α] [DecidableEq α]
    (π : Perm α) {d₀ d₁ : α} (hne : d₀ ≠ d₁) :
    numOrbits (splicePair π hne) =
      if π d₀ = d₀ ∧ π d₁ = d₁ then numOrbits π - 2
      else if (π d₀ = d₀ ∨ π d₁ = d₁) ∨ (π d₀ = d₁ ∧ π d₁ = d₀) then numOrbits π - 1
      else numOrbits π := by
  unfold splicePair
  dsimp only
  rw [numOrbits_permCongr, numOrbits_splice, numOrbits_splice]
  have happ : ((splice π d₀) ⟨d₁, hne.symm⟩).1 = if π d₁ = d₀ then π d₀ else π d₁ :=
    splice_apply_val π d₀ ⟨d₁, hne.symm⟩
  have hfix1 : (splice π d₀) ⟨d₁, hne.symm⟩ = ⟨d₁, hne.symm⟩ ↔
      (if π d₁ = d₀ then π d₀ else π d₁) = d₁ := by
    rw [← Subtype.val_inj, happ]
  by_cases h0 : π d₀ = d₀
  · by_cases h1 : π d₁ = d₁
    · have hf1 : (splice π d₀) ⟨d₁, hne.symm⟩ = ⟨d₁, hne.symm⟩ := by
        rw [hfix1]; simp [h1, hne.symm]
      simp only [hf1, h0, h1, and_self, ↓reduceIte]
      omega
    · have hd10 : π d₁ ≠ d₀ := fun hEq => hne (π.injective (h0.trans hEq.symm))
      have hf1 : (splice π d₀) ⟨d₁, hne.symm⟩ ≠ ⟨d₁, hne.symm⟩ := by
        rw [ne_eq, hfix1]; simp [hd10, h1]
      simp only [hf1, h0, h1, and_false, true_or, ↓reduceIte]
  · by_cases h1 : π d₁ = d₁
    · have hf1 : (splice π d₀) ⟨d₁, hne.symm⟩ = ⟨d₁, hne.symm⟩ := by
        rw [hfix1]; simp [h1, hne.symm]
      simp only [hf1, h0, h1, false_and, or_true, true_or, ↓reduceIte]
    · by_cases hswap : π d₀ = d₁ ∧ π d₁ = d₀
      · have hf1 : (splice π d₀) ⟨d₁, hne.symm⟩ = ⟨d₁, hne.symm⟩ := by
          rw [hfix1]; simp [hswap.1, hswap.2]
        simp only [hf1, hswap, hne, hne.symm, and_self, or_true, ↓reduceIte]
      · have hf1 : (splice π d₀) ⟨d₁, hne.symm⟩ ≠ ⟨d₁, hne.symm⟩ := by
          rw [ne_eq, hfix1]
          by_cases hd10 : π d₁ = d₀
          · simp only [hd10, ↓reduceIte]; exact fun h01 => hswap ⟨h01, hd10⟩
          · simp only [hd10, ↓reduceIte]; exact h1
        simp only [hf1, h0, h1, hswap, false_and, or_self, ↓reduceIte]

lemma splice_mul_of_fixed {α : Type*} [DecidableEq α] (π g : Perm α) (d : α) (hgd : g d = d) :
    splice (π * g) d = splice π d * dropFixed g d hgd := by
  ext x
  have h1 := splice_apply_val (π * g) d x
  have h2 := splice_apply_val π d (dropFixed g d hgd x)
  have hgx : (dropFixed g d hgd x).1 = g x.1 := rfl
  change ((splice (π * g) d) x).1 = ((splice π d) (dropFixed g d hgd x)).1
  rw [h1, h2, hgx]
  simp only [Perm.mul_apply, hgd]

def restrictInvolutionPair {α : Type*} (e : Perm α) (he_inv : Function.Involutive e)
    (d₀ : α) : Perm {x : α // x ≠ d₀ ∧ x ≠ e d₀} :=
  e.subtypePerm fun x => by
    constructor
    · rintro ⟨hex0, hex1⟩
      refine ⟨fun h => hex1 (by rw [h]),
              fun h => hex0 (by rw [h, he_inv d₀])⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨fun h => hx1 (by rw [← h, he_inv x]),
              fun h => hx0 (e.injective h)⟩

/-- Exact algebraic identity expressing the face permutation after deleting `{d₀, e d₀}`
as `splicePair ((σ * e) * Equiv.swap d₀ (e d₀))`. -/
lemma face_perm_splicePair {α : Type*} [DecidableEq α] (e σ : Perm α)
    (he_inv : Function.Involutive e) (d₀ : α) (hd₀ : d₀ ≠ e d₀) :
    splicePair σ hd₀ * restrictInvolutionPair e he_inv d₀ =
      splicePair ((σ * e) * Equiv.swap d₀ (e d₀)) hd₀ := by
  let g : Perm α := e * Equiv.swap d₀ (e d₀)
  have hgd₀ : g d₀ = d₀ := by simp [g, he_inv d₀]
  have hgd₁ : g (e d₀) = e d₀ := by simp [g]
  have hmul : (σ * e) * Equiv.swap d₀ (e d₀) = σ * g := mul_assoc σ e _
  rw [hmul]
  let d₁' : {x : α // x ≠ d₀} := ⟨e d₀, hd₀.symm⟩
  let g₁ := dropFixed g d₀ hgd₀
  have hg₁d₁' : g₁ d₁' = d₁' := Subtype.ext hgd₁
  let g₂ := dropFixed g₁ d₁' hg₁d₁'
  unfold splicePair
  dsimp only
  rw [splice_mul_of_fixed σ g d₀ hgd₀]
  change _ = Equiv.permCongr _ (splice (splice σ d₀ * g₁) d₁')
  rw [splice_mul_of_fixed (splice σ d₀) g₁ d₁' hg₁d₁']
  ext x
  simp only [Perm.mul_apply, Equiv.permCongr_apply]
  let e' := restrictInvolutionPair e he_inv d₀
  have harg : (e' x).1 = g x.1 := by
    change e x.1 = e (Equiv.swap d₀ (e d₀) x.1)
    rw [Equiv.swap_apply_of_ne_of_ne x.2.1 x.2.2]
  have hsub :
      (⟨⟨(e' x).1, (e' x).2.1⟩, fun h => (e' x).2.2 (congrArg Subtype.val h)⟩ :
        {y : {x : α // x ≠ d₀} // y ≠ d₁'}) =
      g₂ ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩ := by
    ext
    exact harg
  change (((splice (splice σ d₀) d₁') ⟨⟨(e' x).1, _⟩, _⟩).1.1) =
    (((splice (splice σ d₀) d₁') (g₂ ⟨⟨x.1, _⟩, _⟩)).1.1)
  rw [hsub]

end

end TLMC.P00000000163
