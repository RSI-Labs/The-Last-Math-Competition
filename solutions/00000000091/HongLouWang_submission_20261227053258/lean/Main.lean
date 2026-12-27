import Mathlib.Combinatorics.HalesJewett
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import PositiveRank
import SquareClasses
import SquareAP

/-! A counterexample to conjecture 00000000091. -/

namespace TLMC.P00000000091

open Combinatorics

/-- Every finite length occurs with nonzero common difference among affine abscissas. -/
def ArbitraryProgressions (E : WeierstrassCurve ℚ) : Prop :=
  ∀ n : ℕ, ∃ a d : ℚ, d ≠ 0 ∧ ∀ i : ℕ, i < n → ∃ y : ℚ, E.toAffine.Equation (a + i * d) y

/-- The rank is the integer module rank of the rational point group. -/
def Conjecture : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → 1 ≤ Module.rank ℤ E.toAffine.Point →
    ArbitraryProgressions E

private theorem rank_bound {G : Type} [AddCommGroup G] (P : G)
    (h : ∀ n : ℕ, 0 < n → n • P ≠ 0) : 1 ≤ Module.rank ℤ G :=
  Module.one_le_rank_iff.mpr ⟨LinearMap.toSpanSingleton ℤ G P,
    (injective_iff_map_eq_zero _).mpr fun z hz ↦ Classical.byContradiction fun hn ↦
      have he : z • P = 0 := hz
      h z.natAbs (Int.natAbs_pos.mpr hn) (by
        rcases Int.natAbs_eq z with e | e <;> rw [e] at he <;> simpa using he)⟩

private def weight {ι : Type} [Fintype ι] {n : ℕ} (v : ι → Fin n) : ℕ :=
  ∑ i, (v i).val

private theorem weight_bound {ι : Type} [Fintype ι] {n : ℕ} (v : ι → Fin n) :
    weight v < Fintype.card ι * n + 1 :=
  Nat.lt_succ_of_le (by
    simpa [weight] using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ (v i).val) n
      (fun i _ ↦ (v i).isLt.le))

/-- Summing the letters on a line gives an arithmetic progression with positive step. -/
private theorem line_weights {ι : Type} [Fintype ι] {n : ℕ} (l : Line (Fin n) ι) :
    ∃ b r : ℕ, 0 < r ∧ ∀ j : Fin n, weight (l j) = b + j.val * r :=
  let fixed : ι → ℕ := fun i ↦ ((l.idxFun i).map Fin.val).getD 0
  let varying : ι → ℕ := fun i ↦ if (l.idxFun i).isNone then 1 else 0
  let ⟨i, hi⟩ := l.proper
  ⟨∑ k, fixed k, ∑ k, varying k,
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, Finset.mem_univ _, by simp [varying, hi]⟩,
    fun j ↦ by
      rw [weight, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        cases h : l.idxFun k <;> simp [fixed, varying, Line.coe_apply, h]⟩

/-- A long progression in a finite union of square classes yields one in the squares. -/
theorem extract_squares {κ : Type} [Finite κ] (c : κ → ℚ) (hc : ∀ i, c i ≠ 0)
    (h : ∀ N : ℕ, ∃ a d : ℚ, d ≠ 0 ∧ ∀ i : ℕ, i < N →
      ∃ k : κ, ∃ t : ℚ, a + i * d = c k * t ^ 2) (n : ℕ) :
    ∃ b e : ℚ, e ≠ 0 ∧ ∀ j : ℕ, j < n → ∃ t : ℚ, t ^ 2 = b + j * e :=
  let ⟨ι, inst, hj⟩ := Line.exists_mono_in_high_dimension (Fin n) κ
  let ⟨a, d, hd, H⟩ := h (Fintype.card ι * n + 1)
  have pick (v : ι → Fin n) := H (weight v) (weight_bound v)
  let ⟨l, k, hl⟩ := hj fun v ↦ (pick v).choose
  let ⟨b, r, hr, hw⟩ := line_weights l
  ⟨(a + b * d) / c k, (r * d) / c k, div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hr.ne') hd)
    (hc k), fun j hj' ↦
    let u : Fin n := ⟨j, hj'⟩
    let ⟨t, ht⟩ := (pick (l u)).choose_spec
    have hcolor : (pick (l u)).choose = k := hl u
    have hweight : weight (l u) = b + j * r := hw u
    ⟨t, by
      rw [hcolor, hweight, Nat.cast_add, Nat.cast_mul] at ht
      field_simp [hc k]
      linarith⟩⟩

/-- Clearing denominators in a pair of simultaneous right-triangle equations. -/
private theorem integer_pair {A D B C : ℚ} (ha : A ≠ 0) (hd : D ≠ 0)
    (hb : A ^ 2 + D ^ 2 = B ^ 2) (hc : A ^ 2 + 4 * D ^ 2 = C ^ 2) :
    ∃ u v b c : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ u ^ 2 + v ^ 2 = b ^ 2 ∧ u ^ 2 + 4 * v ^ 2 = c ^ 2 :=
  let q := A / D
  let u := q.num
  let v : ℤ := q.den
  have hu : u ≠ 0 := Rat.num_ne_zero.mpr (div_ne_zero ha hd)
  have hv : v ≠ 0 := Int.ofNat_ne_zero.mpr q.den_ne_zero
  have eu : (u : ℚ) = A / D * v := by simp [u, v, q]
  have lift (k : ℤ) (w : ℚ) (hw : A ^ 2 + k * D ^ 2 = w ^ 2) :
      ∃ z : ℤ, u ^ 2 + k * v ^ 2 = z ^ 2 :=
    (Rat.isSquare_intCast_iff.mp ((isSquare_iff_exists_sq _).mpr ⟨w / D * v, by
      push_cast
      rw [eu]
      field_simp
      simpa only [mul_comm (D ^ 2)] using hw⟩)).exists_sq
  let ⟨b, h₁⟩ := lift 1 B (by simpa using hb)
  let ⟨c, h₂⟩ := lift 4 C (by simpa using hc)
  ⟨u, v, b, c, hu, hv, by simpa using h₁, h₂⟩

/-- The inner four terms of six squares are positive. Their products give two triangles. -/
private theorem triangles {a d : ℚ} (hd : d ≠ 0)
    (h : ∀ i : ℕ, i < 6 → ∃ y : ℚ, y ^ 2 = a + i * d) :
    ∃ u v b c : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ u ^ 2 + v ^ 2 = b ^ 2 ∧ u ^ 2 + 4 * v ^ 2 = c ^ 2 :=
  let ⟨p, hp⟩ := h 0 (by decide)
  let ⟨q, hq⟩ := h 5 (by decide)
  let ⟨w, hw⟩ := h 1 (by decide)
  let ⟨x, hx⟩ := h 2 (by decide)
  let ⟨y, hy⟩ := h 3 (by decide)
  let ⟨z, hz⟩ := h 4 (by decide)
  have hp' : 0 ≤ a := by simpa [hp] using sq_nonneg p
  have hq' : 0 ≤ a + 5 * d := by simpa [hq] using sq_nonneg q
  have h₁ : 0 < a + d := by rcases hd.lt_or_gt with ht | ht <;> linarith
  have h₄ : 0 < a + 4 * d := by rcases hd.lt_or_gt with ht | ht <;> linarith
  have e : (3 * (w * x * y * z)) ^ 2 =
      9 * (a + d) * (a + 2 * d) * (a + 3 * d) * (a + 4 * d) := by
    simp only [mul_pow, hw, hx, hy, hz]
    norm_num
    ring
  integer_pair (A := (a + 4 * d) ^ 2 - (a + d) ^ 2) (D := 3 * (w * x * y * z))
    (B := (a + 4 * d) ^ 2 + (a + 4 * d) * (a + d) + (a + d) ^ 2)
    (C := (a + 4 * d) ^ 2 + 4 * (a + 4 * d) * (a + d) + (a + d) ^ 2)
    (by rw [sq_sub_sq]; exact mul_ne_zero (by linarith) (fun e ↦ hd (by linarith)))
    (fun hzero ↦ by
      have h₂ : 0 < a + 2 * d := by linarith
      have h₃ : 0 < a + 3 * d := by linarith
      rw [hzero, zero_pow (by decide : 2 ≠ 0)] at e
      exact (ne_of_gt (by positivity)) e.symm)
    (by rw [e]; ring) (by rw [e]; ring)

theorem counterCurve_rank : 1 ≤ Module.rank ℤ counterCurve.toAffine.Point :=
  let ⟨P, hP⟩ := counterCurve_infinite_order
  rank_bound P hP

private theorem pair_of_progressions (ap : ArbitraryProgressions counterCurve) :
    ∃ u v b c : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ u ^ 2 + v ^ 2 = b ^ 2 ∧ u ^ 2 + 4 * v ^ 2 = c ^ 2 :=
  let ⟨a, d, hd, h⟩ := extract_squares squareClass squareClass_nonzero (fun N ↦
    let ⟨b, e, he, heq⟩ := ap N
    ⟨b, e, he, fun i hi ↦
      let ⟨y, hy⟩ := heq i hi
      exists_square_class _ y (by
        simpa [WeierstrassCurve.Affine.equation_iff, counterCurve, sub_eq_add_neg] using hy)⟩) 6
  triangles hd h

/-- The explicit curve has no arbitrarily long progressions of rational abscissas. -/
theorem counterCurve_bounded : ¬ ArbitraryProgressions counterCurve := fun ap ↦
  let ⟨_, _, _, _, ha, hd, hb, hc⟩ := pair_of_progressions ap
  no_pair ha hd hb hc

/-- Conjecture 00000000091 fails on the curve `y² = x³ - 36x`. -/
theorem main : ¬ Conjecture := fun H ↦
  counterCurve_bounded (H counterCurve counterCurve_elliptic counterCurve_rank)

end TLMC.P00000000091
