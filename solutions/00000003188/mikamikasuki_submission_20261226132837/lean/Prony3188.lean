import Grid3188
import Frequencies3188
import Roots3188

namespace Prony3188
noncomputable section

def base (M : ℕ) := node (1 / (M : ℝ))
def sample {M : ℕ} (a b : ℂ) (i j : Fin M) (k : ℕ) :=
  a * (base M ^ k)^i.val + b * (base M ^ k)^j.val

lemma eval_node {M : ℕ} (i : Fin M) (k : ℕ) :
    (base M ^ k)^i.val = node (freq i)^k := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  unfold base node freq
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 2
  ring

theorem identify {M : ℕ} (a b c d : ℂ) (i j u v : Fin M)
    (ha : a ≠ 0) (hb : b ≠ 0) (hij : i ≠ j)
    (h : ∀ k : ℕ, k < 4 → sample a b i j k = sample c d u v k) :
    ((i,a) = (u,c) ∧ (j,b) = (v,d)) ∨ ((i,a) = (v,d) ∧ (j,b) = (u,c)) := by
  have inj : Function.Injective (fun r : Fin M => node (freq r)) := by
    intro r s he
    exact freq_inj (node_injective_on_unit _ _ (freq_mem r).1 (freq_mem r).2
      (freq_mem s).1 (freq_mem s).2 he)
  simp only [sample,eval_node] at h
  have hu := two_atom_unique _ _ _ _ _ _ _ _ ha hb (inj.ne hij)
    (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide))
  have liftEq {r s : Fin M} {x y : ℂ} (e : (node (freq r), x) = (node (freq s), y)) :
      (r,x) = (s,y) := Prod.ext (inj (congrArg Prod.fst e)) (Prod.mk.inj e).2
  rcases hu with ⟨p,q⟩|⟨p,q⟩
  · exact Or.inl ⟨liftEq p,liftEq q⟩
  · exact Or.inr ⟨liftEq p,liftEq q⟩

theorem disproof (δ : ℝ) (hd : 0 < δ) :
    ∃ M : ℕ, 4 < M ∧ ∃ i j : Fin M, i ≠ j ∧ freq i = 0 ∧ 0 < freq j ∧
    freq j < δ ∧ freq j < 1/4 ∧ ∀ (c d : ℂ) (u v : Fin M),
      (∀ k : ℕ, k < 4 → sample 1 1 i j k = sample c d u v k) →
      ((i,(1:ℂ)) = (u,c) ∧ (j,(1:ℂ)) = (v,d)) ∨
      ((i,(1:ℂ)) = (v,d) ∧ (j,(1:ℂ)) = (u,c)) := by
  obtain ⟨M,hM,i,j,he,hz,hp,hs,hl⟩ := close_grid δ hd
  exact ⟨M,hM,i,j,he,hz,hp,hs,hl,fun c d u v =>
    identify 1 1 c d i j u v one_ne_zero one_ne_zero he⟩

#print axioms identify
#print axioms disproof
end
end Prony3188
