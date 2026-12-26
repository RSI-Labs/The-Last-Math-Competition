import Log1207
import Sub1207
import Sparse1207

open Sub1207 Sparse1207
open scoped Classical
namespace Octal1207

/-- Zero before the point. After it, digit 3 permits exhausting the heap
or leaving one nonempty heap. No digit allows splitting. -/
noncomputable def digit (k : ℕ) : Fin 8 := if k ∈ D then 3 else 0

theorem digit_zero : digit 0 = 0 := by
  have h : 0 ∉ D := by
    rintro ⟨i,j,hij,he⟩
    have hs : i^2 < j^2 := by simpa [pow_two] using Nat.mul_self_lt_mul_self hij
    have ht : (2:ℕ)^(i^2) < 2^(j^2) := Nat.pow_lt_pow_right (by decide) hs
    omega
  simp [digit,h]

theorem digit_moves (n k : ℕ) :
    k ∈ moves (fun k => k ∈ D) n ↔ 1 ≤ k ∧ k ≤ n ∧ (digit k).val.testBit (if k = n then 0 else 1) = true := by
  have hb : (digit k).val.testBit (if k = n then 0 else 1) = true ↔ k ∈ D := by
    by_cases h : k ∈ D
    · rw [digit, if_pos h, iff_true_intro h]
      split <;> decide
    · rw [digit, if_neg h, iff_false_intro h]
      split <;> decide
  rw [hb]
  simp [moves, and_assoc]

theorem no_split (k : ℕ) : (digit k).val.testBit 2 = false := by
  unfold digit
  split <;> decide

noncomputable def G := grundy (fun k => k ∈ D)
noncomputable def peak (n : ℕ) := (Finset.range (n+1)).sup G

theorem peak_bound (n : ℕ) : peak n ≤ 4 * (Nat.log 2 n + 1) := by
  apply Finset.sup_le
  intro m hm
  apply (grundy_le_allowed_subtractions (fun k => k ∈ D) m).trans
  apply le_trans _ (card_DWithin_le n)
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter,Finset.mem_Icc] at hk
  exact Finset.mem_filter.mpr ⟨lt_of_le_of_lt hk.1.2 (Finset.mem_range.mp hm) |>
    Finset.mem_range.mpr, hk.2⟩

def a (i : ℕ) : ℕ := 2^(i^2)

theorem clique {i j : ℕ} (h : i < j) : G (a j) ≠ G (a i) := by
  have hs : i^2 < j^2 := by simpa [pow_two] using Nat.mul_self_lt_mul_self h
  have ht : a i < a j := Nat.pow_lt_pow_right (by decide) hs
  have hd : a j - a i ∈ D := ⟨i,j,h,rfl⟩
  have hn := grundy_ne_of_legal_subtraction (fun k => k ∈ D) hd (by omega) (Nat.sub_le (a j) (a i))
  rw [Nat.sub_sub_self ht.le] at hn
  exact hn

theorem unbounded (B : ℕ) : ∃ n, B < G n := by
  by_contra! h
  let f : ℕ → Fin (B+1) := fun i => ⟨G (a i),Nat.lt_succ_of_le (h _)⟩
  have hf : Function.Injective f := by
    intro i j he
    have e : G (a i) = G (a j) := congrArg Fin.val he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (clique hij e.symm).elim
    · exact hij
    · exact (clique hij e).elim
  exact (Set.infinite_range_of_injective hf) (Set.toFinite _)


theorem peaks :
    (∀ B : ℕ, ∃ n, B < peak n) ∧
    ∀ n : ℕ, 2 ≤ n → (peak n : ℝ) ≤ (8 / Real.log 2) * Real.log n := by
  constructor
  · intro B
    obtain ⟨n,h⟩ := unbounded B
    exact ⟨n,h.trans_le (Finset.le_sup (f := G) (Finset.mem_range.mpr (Nat.lt_succ_self n)))⟩
  · intro n hn
    exact le_trans (by exact_mod_cast peak_bound n) (nat_log_bound_real n hn)

/-- Octal move semantics for codes without a splitting bit. -/
def legal (c : ℕ → Fin 8) (n : ℕ) :=
  (Finset.Icc 1 n).filter fun k => (c k).val.testBit (if k = n then 0 else 1) = true

theorem construction :
    ∃ (c : ℕ → Fin 8) (g : ℕ → ℕ),
    c 0 = 0 ∧ (∀ k, (c k).val.testBit 2 = false) ∧
    (∀ n, g n = mex ((legal c n).image (fun k => g (n-k)))) ∧
    (∀ B, ∃ n, B < g n) ∧
    ∀ n : ℕ, 2 ≤ n → (((Finset.range (n+1)).sup g : ℕ) : ℝ) ≤
      (8 / Real.log 2) * Real.log n := by
  refine ⟨digit,G,digit_zero,no_split,?_,unbounded,peaks.2⟩
  intro n
  have hl : legal digit n = moves (fun k => k ∈ D) n := by
    ext k
    rw [digit_moves]
    simp [legal,and_assoc]
  rw [hl]
  refine (grundy_eq (fun k => k ∈ D) n).trans ?_
  congr 1
  ext x
  simp [successors,G]

end Octal1207
#print axioms Octal1207.construction
#print axioms Octal1207.peaks
