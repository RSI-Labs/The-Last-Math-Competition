module

public import Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.NumberTheory.PrimeCounting

public section

namespace TLMC.P00000000110

/-- Reflection in a fixed sum preserves uniqueness of equal-length multiset sums. -/
private theorem reflectBh {h c : ℕ} {A S : Finset ℕ} (hb : IsBh h A)
    (hr : ∀ x ∈ S, x ≤ c ∧ c - x ∈ A) : IsBh h S := by
  let r : ℕ → ℕ := fun x ↦ c - x
  have reflect (w : Multiset ℕ) (hw : ∀ x ∈ w, x ∈ S) :
      (∀ x ∈ w.map r, x ∈ A) ∧ (w.map r).sum + w.sum = w.card • c ∧
      (w.map r).map r = w := by
    have le (x) (hx : x ∈ w) := (hr x (hw x hx)).1
    have hconst : w.map (fun x ↦ r x + x) = w.map (fun _ ↦ c) :=
      Multiset.map_congr rfl fun x hx ↦ Nat.sub_add_cancel (le x hx)
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      exact (hr y (hw y hy)).2
    · simpa only [Multiset.sum_map_add (f := r) (g := fun x ↦ x), Multiset.map_id',
        Multiset.map_const', Multiset.sum_replicate] using congrArg Multiset.sum hconst
    · rw [Multiset.map_map]
      exact (Multiset.map_congr (g := fun x ↦ x) rfl fun x hx ↦
        Nat.sub_sub_self (le x hx)).trans (Multiset.map_id' w)
  intro s t hs ht hS hT he
  obtain ⟨ms, es, rs⟩ := reflect s hS
  obtain ⟨mt, et, rt⟩ := reflect t hT
  rw [hs, he] at es
  rw [ht] at et
  have eq := hb (s.map r) (t.map r) (by simpa using hs) (by simpa using ht) ms mt
    (Nat.add_right_cancel (es.trans et.symm))
  exact rs.symm.trans ((congrArg (Multiset.map r) eq).trans rt)

/-- A largest sum fiber of pairs `(a,p)` gives a large reflected subset of the primes. -/
theorem average (h N : ℕ) (A : Finset ℕ) (ha : ∀ a ∈ A, a < N) (hb : IsBh h A) (hn : 0 < N) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ p ≤ N) ∧ IsBh h S ∧
      A.card * Nat.primeCounting N ≤ (2 * N) * S.card := by
  let D := A ×ˢ N.primesLE
  let T := Finset.Ioc 0 (2 * N)
  let f : ℕ × ℕ → ℕ := fun z ↦ z.2 + z.1
  let F (k : ℕ) := D.filter (fun z ↦ f z = k)
  have hmap : ∀ z ∈ D, f z ∈ T := by
    intro z hz
    obtain ⟨hzA, hzP⟩ := Finset.mem_product.mp hz
    have h₁ := ha z.1 hzA
    have h₂ := Nat.le_of_mem_primesLE hzP
    have h₃ := Nat.one_lt_of_mem_primesLE hzP
    exact Finset.mem_Ioc.mpr (by dsimp [f]; omega)
  have hT : T.Nonempty := ⟨1, Finset.mem_Ioc.mpr (by omega)⟩
  obtain ⟨c, _, hmax⟩ := Finset.exists_max_image T (fun k ↦ (F k).card) hT
  let S := (F c).image Prod.snd
  have props (p) (hp : p ∈ S) : (Nat.Prime p ∧ p ≤ N) ∧ (p ≤ c ∧ c - p ∈ A) := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hzD, he⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzA, hzP⟩ := Finset.mem_product.mp hzD
    change z.2 + z.1 = c at he
    refine ⟨(Nat.mem_primesLE.mp hzP).symm, by omega, ?_⟩
    rwa [show c - z.2 = z.1 by omega]
  refine ⟨S, fun p hp ↦ (props p hp).1, reflectBh (c := c) hb (fun p hp ↦ (props p hp).2), ?_⟩
  have hcard : S.card = (F c).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have ex : x.2 + x.1 = c := (Finset.mem_filter.mp hx).2
    have ey : y.2 + y.1 = c := (Finset.mem_filter.mp hy).2
    exact Prod.ext (by omega) he
  have hle := Finset.card_le_mul_card_image_of_maps_to (f := f) hmap (F c).card hmax
  rw [hcard, mul_comm (2 * N)]
  simpa only [D, T, Finset.card_product, Nat.primesLE_card_eq_primeCounting, Nat.card_Ioc,
    Nat.sub_zero] using hle

end TLMC.P00000000110
