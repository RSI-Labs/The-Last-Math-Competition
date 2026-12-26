import Base3164
namespace Frames3164
noncomputable section

def bases : Dict :=
  ![![1,0,0], ![0,1,0], ![0,0,1],
    ![1/3,-2/3,-2/3], ![-2/3,1/3,-2/3], ![-2/3,-2/3,1/3]]

lemma bases_unit : UnitCols bases := by
  intro i
  fin_cases i <;> norm_num [gram,bases,Fin.sum_univ_succ]

lemma bases_tight : Tight bases := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [bases,Fin.sum_univ_succ]

lemma row_total (i : Fin 6) : (∑ j, |gram bases i j|) = 8/3 := by
  fin_cases i <;> norm_num [gram,bases,Fin.sum_univ_succ,abs_of_neg]

abbrev Test := {p : Fin 6 × Finset (Fin 6) // p.2.card = 4 ∧ p.1 ∉ p.2}
def sample : Test := ⟨(0,{1,2,3,4}), by decide⟩
def score (d : Dict) (p : Test) := ∑ j ∈ p.val.2, |gram d p.val.1 j|
def cumulative (d : Dict) := sSup (Set.range (score d))

theorem bases_bound : cumulative bases ≤ 5/3 := by
  apply csSup_le (Set.range_nonempty_iff_nonempty.mpr ⟨sample⟩)
  rintro _ ⟨p,rfl⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (insert p.val.1 p.val.2))
    (f := fun j => |gram bases p.val.1 j|) (fun _ _ _ => abs_nonneg _)
  rw [Finset.sum_insert p.property.2, bases_unit p.val.1, abs_one, row_total] at h
  unfold score
  linarith

lemma le_cumulative (d : Dict) (p : Test) : score d p ≤ cumulative d :=
  le_csSup (Set.finite_range (score d)).bddAbove (Set.mem_range_self p)

end
end Frames3164

namespace Frames3164
lemma exact_bases : cumulative bases = 5/3 := by
  apply le_antisymm bases_bound
  let p : Test := ⟨(0,{1,3,4,5}), by decide⟩
  have h : score bases p = 5/3 := by
    change (∑ j ∈ ({1,3,4,5} : Finset (Fin 6)), |gram bases 0 j|) = 5/3
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have ev (j : Fin 6) : gram bases 0 j = bases j 0 := by norm_num [gram,bases,Fin.sum_univ_succ]
    simp only [ev]
    change |(0:ℝ)| + (|1/3| + (|(-2)/3| + |(-2)/3|)) = 5/3
    norm_num
  rw [← h]
  exact le_cumulative bases p
#print axioms exact_bases
end Frames3164
