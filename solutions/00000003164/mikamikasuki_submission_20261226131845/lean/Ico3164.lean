import Base3164
import Mathlib.Tactic.FinCases

namespace Frames3164
noncomputable section

def phi : ℝ := (1 + Real.sqrt 5) / 2
def nrm : ℝ := Real.sqrt (phi + 2)

lemma phi_sq : phi ^ 2 = phi + 1 := by
  dsimp [phi]
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  nlinarith

lemma phi_pos : 0 < phi := by
  unfold phi
  positivity

lemma nrm_sq : nrm ^ 2 = phi + 2 := by
  unfold nrm
  exact Real.sq_sqrt (by unfold phi; positivity)

lemma nrm_pos : 0 < nrm := by
  unfold nrm
  apply Real.sqrt_pos.2
  unfold phi
  positivity

/-- Six antipodal lines through the vertices of a regular icosahedron. -/
def raw (i : Fin 6) (k : Fin 3) : ℝ :=
  match i.val, k.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => phi
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => -phi
  | 2, 0 => 1 | 2, 1 => phi | 2, 2 => 0
  | 3, 0 => 1 | 3, 1 => -phi | 3, 2 => 0
  | 4, 0 => phi | 4, 1 => 0 | 4, 2 => 1
  | 5, 0 => -phi | 5, 1 => 0 | 5, 2 => 1
  | _, _ => 0

def ico : Dict := fun i k => raw i k / nrm

private def rawGram (i j : Fin 6) : ℝ := ∑ k : Fin 3, raw i k * raw j k

private theorem rawGram_diag (i : Fin 6) : rawGram i i = phi + 2 := by
  fin_cases i <;> simp [rawGram, raw, Fin.sum_univ_three] <;> nlinarith [phi_sq]

set_option maxHeartbeats 0 in
private theorem rawGram_off (i j : Fin 6) (hij : i ≠ j) :
    rawGram i j = phi ∨ rawGram i j = -phi := by
  fin_cases i <;> fin_cases j <;>
    simp_all [rawGram, raw, Fin.sum_univ_three] <;>
    first | (left; nlinarith [phi_sq]) | (right; nlinarith [phi_sq])

private theorem rawFrame (a b : Fin 3) :
    (∑ i : Fin 6, raw i a * raw i b) = if a = b then 2 * (phi + 2) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [raw, Fin.sum_univ_succ] <;> nlinarith [phi_sq]

private theorem invNrmSq : nrm⁻¹ * nrm⁻¹ = (phi + 2)⁻¹ := by
  calc
    nrm⁻¹ * nrm⁻¹ = (nrm⁻¹) ^ 2 := by ring
    _ = (nrm ^ 2)⁻¹ := by rw [← inv_pow]
    _ = (phi + 2)⁻¹ := by rw [nrm_sq]

private theorem gram_ico (i j : Fin 6) :
    gram ico i j = rawGram i j / (phi + 2) := by
  unfold gram ico rawGram
  simp_rw [div_eq_mul_inv]
  calc
    (∑ k : Fin 3, raw i k * nrm⁻¹ * (raw j k * nrm⁻¹)) =
        ∑ k : Fin 3, (raw i k * raw j k) * (nrm⁻¹ * nrm⁻¹) := by
          apply Finset.sum_congr rfl
          intro k hk
          ring
    _ = (∑ k : Fin 3, raw i k * raw j k) * (nrm⁻¹ * nrm⁻¹) := by rw [Finset.sum_mul]
    _ = (∑ k : Fin 3, raw i k * raw j k) / (phi + 2) := by
          rw [invNrmSq, div_eq_mul_inv]

private theorem frame_ico (a b : Fin 3) :
    (∑ i : Fin 6, ico i a * ico i b) =
      (∑ i : Fin 6, raw i a * raw i b) / (phi + 2) := by
  unfold ico
  simp_rw [div_eq_mul_inv]
  calc
    (∑ i : Fin 6, raw i a * nrm⁻¹ * (raw i b * nrm⁻¹)) =
        ∑ i : Fin 6, (raw i a * raw i b) * (nrm⁻¹ * nrm⁻¹) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = (∑ i : Fin 6, raw i a * raw i b) * (nrm⁻¹ * nrm⁻¹) := by rw [Finset.sum_mul]
    _ = (∑ i : Fin 6, raw i a * raw i b) / (phi + 2) := by
          rw [invNrmSq, div_eq_mul_inv]

theorem ico_unitCols : UnitCols ico := by
  intro i
  rw [gram_ico, rawGram_diag]
  exact div_self (by linarith [phi_pos])

theorem ico_tight : Tight ico := by
  intro a b
  rw [frame_ico, rawFrame]
  split_ifs with h
  · have hpos : 0 < phi + 2 := by linarith [phi_pos]
    field_simp [ne_of_gt hpos]
  · simp

theorem ico_equiangular : ∃ c : ℝ, ∀ i j, i ≠ j → |gram ico i j| = c := by
  refine ⟨phi / (phi + 2), ?_⟩
  intro i j hij
  rw [gram_ico]
  rcases rawGram_off i j hij with h | h
  · rw [h, abs_div, abs_of_pos phi_pos, abs_of_pos (by linarith [phi_pos])]
  · rw [h, abs_div, abs_of_neg (by linarith [phi_pos]), abs_of_pos (by linarith [phi_pos])]
    ring

theorem icoETF : ETF ico := ⟨ico_unitCols, ico_tight, ico_equiangular⟩

end
end Frames3164
