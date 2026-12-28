import Std

namespace DPGap
namespace Counting

variable {α β : Type} {m n q : Nat}

/-- Enumerate functions by choosing one value from the list at each coordinate. -/
def tuples : (n : Nat) → (Fin n → List α) → List (Fin n → α)
  | 0, _ => [Fin.elim0]
  | n+1, L =>
      (L 0).flatMap fun a =>
        (tuples n (fun i => L i.succ)).map fun t => Fin.cases (motive := fun _ => α) a t

theorem tuples_mem (L : Fin n → List α) (f : Fin n → α)
    (h : ∀ i, f i ∈ L i) : f ∈ tuples n L := by
  induction n with
  | zero =>
    apply List.mem_singleton.mpr
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [tuples]
    refine List.mem_flatMap.mpr ⟨f 0, h 0, List.mem_map.mpr ⟨fun i => f i.succ,
      ih _ _ (fun i => h i.succ), ?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp

theorem block_length (L : List α) (B : α → List β)
    (h : ∀ i, (B i).length = m) : (L.flatMap B).length = L.length * m := by
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => m) (fun i _ => h i),
      List.map_const', List.sum_replicate_nat]

theorem tuples_length (L : Fin n → List α)
    (h : ∀ i, (L i).length = m) : (tuples n L).length = m ^ n := by
  induction n with
  | zero => simp [tuples]
  | succ n ih =>
    rw [tuples, Nat.pow_succ, Nat.mul_comm]
    have tail := ih (fun i => L i.succ) (fun i => h i.succ)
    refine Eq.trans (block_length _ _ (m := m ^ n) ?_) (by rw [h 0])
    intro a
    exact (List.length_map _).trans tail

theorem tuples_nodup (L : Fin n → List α)
    (h : ∀ i, (L i).Nodup) : (tuples n L).Nodup := by
  induction n with
  | zero => simp [tuples]
  | succ n ih =>
    rw [tuples]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      have tail := ih (fun i => L i.succ) (fun i => h i.succ)
      apply List.Pairwise.imp _ tail
      intro x y ne eq
      apply ne
      funext i
      simpa using congrFun eq i.succ
    · apply List.Pairwise.imp _ (h 0)
      intro x y ne u hu v hv eq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
      apply ne
      simpa using congrFun eq 0

theorem count_le {L R : List α} (h : L.Nodup) (sub : ∀ a ∈ L, a ∈ R) :
    L.length ≤ R.length := by
  classical
  induction L generalizing R with
  | nil => exact Nat.zero_le _
  | cons a L ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp h
    have ar := sub a (List.mem_cons_self ..)
    have shrunk : L.length ≤ (R.erase a).length := by
      apply ih nd
      intro b hb
      have ne : b ≠ a := fun e => fresh (e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (sub b (List.mem_cons_of_mem _ hb))
    rw [List.length_erase_of_mem ar] at shrunk
    have := List.length_pos_of_mem ar
    rw [List.length_cons]
    omega

theorem color_mem (a : Fin q) : a ∈ List.finRange q := by
  apply List.mem_iff_getElem.mpr
  refine ⟨a.val, by simp, ?_⟩
  rw [List.getElem_finRange]
  exact Fin.ext rfl

theorem colors_nodup (q : Nat) : (List.finRange q).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  rw [List.getElem_finRange, List.getElem_finRange] at eq
  have : i = j := congrArg Fin.val eq
  omega

/-- A shift matching a given pair of local colors. -/
def forbidden (x y : Fin q) : Fin q :=
  if h : x.val ≤ y.val then ⟨y.val - x.val, by omega⟩
  else ⟨y.val + q - x.val, by omega⟩

theorem forbidden_spec (x y : Fin q) : y = x + forbidden x y := by
  apply Fin.ext
  rw [Fin.val_add]
  unfold forbidden
  split
  · change y.val = (x.val + (y.val - x.val)) % q
    rw [show x.val + (y.val - x.val) = y.val by omega, Nat.mod_eq_of_lt y.isLt]
  · change y.val = (x.val + (y.val + q - x.val)) % q
    rw [show x.val + (y.val + q - x.val) = y.val + q by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt y.isLt]

def matrices (n : Nat) (entries : Fin n → Fin n → List (Fin q)) :=
  tuples n (fun i => tuples n (entries i))

theorem matrices_length (L : Fin n → Fin n → List (Fin q))
    (h : ∀ i j, (L i j).length = m) : (matrices n L).length = m ^ (n*n) := by
  rw [Nat.pow_mul]
  exact tuples_length _ (fun i => tuples_length _ (h i))

/-- Matrices that could be avoided by the chosen pair of color vectors. -/
def allowed (a b : Fin n → Fin q) :=
  matrices n fun i j => (List.finRange q).erase (forbidden (a i) (b j))

theorem allowed_length (a b : Fin n → Fin q) :
    (allowed a b).length = (q-1) ^ (n*n) := by
  apply matrices_length
  intro i j
  rw [List.length_erase_of_mem (color_mem _), List.length_finRange]

theorem allowed_mem (a b : Fin n → Fin q) (s : Fin n → Fin n → Fin q)
    (h : ∀ i j, b j ≠ a i + s i j) : s ∈ allowed a b := by
  apply tuples_mem
  intro i
  apply tuples_mem
  intro j
  have ne : s i j ≠ forbidden (a i) (b j) := by
    intro eq
    apply h i j
    rw [eq]
    exact forbidden_spec _ _
  exact (List.mem_erase_of_ne ne).mpr (color_mem _)

end Counting

open Counting

/-- If the union bound is strict, some cyclic correspondence assignment
on the complete bipartite graph blocks every pair of color vectors. -/
theorem badShift (q n : Nat) (_hq : 2 ≤ q)
    (h : q ^ (2*n) * (q-1) ^ (n*n) < q ^ (n*n)) :
    ∃ s : Fin n → Fin n → Fin q, ∀ a b : Fin n → Fin q, ∃ i j, b j = a i + s i j := by
  classical
  let vectors := tuples n (fun _ => List.finRange q)
  let good := vectors.flatMap fun a => vectors.flatMap (allowed a)
  let all := matrices n (fun _ _ => List.finRange q)
  have vlen : vectors.length = q^n := tuples_length _ (fun _ => List.length_finRange)
  have glen : good.length = q^(2*n) * (q-1)^(n*n) := by
    have block : ∀ a, (vectors.flatMap (allowed a)).length =
        vectors.length * (q-1)^(n*n) := fun a => block_length _ _ (allowed_length a)
    unfold good
    rw [block_length _ _ block, vlen, ← Nat.mul_assoc, ← Nat.pow_add, Nat.two_mul]
  have alen : all.length = q^(n*n) := matrices_length _ (fun _ _ => List.length_finRange)
  have nd : all.Nodup := tuples_nodup _ fun _ => tuples_nodup _ fun _ => colors_nodup q
  apply Classical.byContradiction
  intro none
  apply Nat.not_le_of_lt h
  rw [← glen, ← alen]
  apply count_le nd
  intro s _
  have evades : ∃ a b : Fin n → Fin q, ∀ i j, b j ≠ a i + s i j := by
    apply Classical.byContradiction
    intro blocks
    apply none
    refine ⟨s, fun a b => ?_⟩
    apply Classical.byContradiction
    intro avoids
    exact blocks ⟨a, b, fun i j e => avoids ⟨i, j, e⟩⟩
  obtain ⟨a, b, hb⟩ := evades
  have mem : ∀ v : Fin n → Fin q, v ∈ vectors :=
    fun v => tuples_mem _ v (fun i => color_mem (v i))
  exact List.mem_flatMap.mpr ⟨a, mem a, List.mem_flatMap.mpr ⟨b, mem b, allowed_mem a b s hb⟩⟩

end DPGap
