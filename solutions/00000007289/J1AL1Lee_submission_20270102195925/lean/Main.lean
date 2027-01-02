import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Multiset.Bind
import Mathlib.Tactic.Ring

/-! Glaisher's theorem through its merging map.

A *merging step* replaces `d` equal parts `a, …, a` by the single part `d * a`.
Starting from any partition, merging in any order terminates at one and the same
partition with no part repeated `d` times. On partitions into parts not divisible
by `d` this is a bijection, whose inverse splits parts. For `d = 2` it matches
odd parts with distinct parts. Mathlib's generating-function proof of Glaisher's
theorem is neither imported nor used. -/

namespace Conjecture7289

open Multiset Relation

/-- One merging step: `d` equal positive parts `a` become one part `d * a`. -/
inductive MergeStep (d : ℕ) : Multiset ℕ → Multiset ℕ → Prop
  | merge (a : ℕ) (r : Multiset ℕ) (ha : 0 < a) :
      MergeStep d (replicate d a + r) ((d * a) ::ₘ r)

/-- Finitely many merging steps. -/
abbrev MergesTo (d : ℕ) : Multiset ℕ → Multiset ℕ → Prop := ReflTransGen (MergeStep d)

/-- No part occurs `d` or more times. -/
def Reduced (d : ℕ) (s : Multiset ℕ) : Prop := ∀ a ∈ s, s.count a < d

/-- Split `x` into `d` copies of `x / d`, recursively, while divisible by `d`. -/
def pieces (d x : ℕ) : Multiset ℕ :=
  if _h : 1 < d ∧ 0 < x ∧ d ∣ x then d • pieces d (x / d) else {x}
termination_by x
decreasing_by exact Nat.div_lt_self _h.2.1 _h.1

/-- Split every part. -/
def split (d : ℕ) (s : Multiset ℕ) : Multiset ℕ := s.bind (pieces d)

variable {d : ℕ}

/-! ### Splitting -/

theorem lt_mul (hd : 1 < d) {a : ℕ} (ha : 0 < a) : a < d * a := by
  simpa using Nat.mul_lt_mul_of_pos_right hd ha

theorem pieces_mul (hd : 1 < d) {a : ℕ} (ha : 0 < a) :
    pieces d (d * a) = d • pieces d a := by
  rw [pieces, dif_pos ⟨hd, Nat.mul_pos (by omega) ha, dvd_mul_right d a⟩,
    Nat.mul_div_cancel_left a (by omega)]

theorem pieces_of_not_dvd {x : ℕ} (hx : ¬ d ∣ x) : pieces d x = {x} := by
  rw [pieces, dif_neg (fun h => hx h.2.2)]

theorem pieces_sum (hd : 1 < d) (x : ℕ) : (pieces d x).sum = x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases h : 0 < x ∧ d ∣ x
    · obtain ⟨hx, a, rfl⟩ := h
      have ha : 0 < a := Nat.pos_of_mul_pos_left hx
      rw [pieces_mul hd ha, sum_nsmul, ih a (lt_mul hd ha), smul_eq_mul]
    · rw [pieces, dif_neg (fun h' => h h'.2), sum_singleton]

theorem pieces_mem (hd : 1 < d) (x : ℕ) (hx : 0 < x) :
    ∀ y ∈ pieces d x, 0 < y ∧ ¬ d ∣ y := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases h : d ∣ x
    · obtain ⟨a, rfl⟩ := h
      have ha : 0 < a := Nat.pos_of_mul_pos_left hx
      intro y hy
      rw [pieces_mul hd ha] at hy
      exact ih a (lt_mul hd ha) ha y (mem_of_mem_nsmul hy)
    · intro y hy
      rw [pieces_of_not_dvd h, mem_singleton] at hy
      exact hy ▸ ⟨hx, h⟩

theorem split_sum (hd : 1 < d) (s : Multiset ℕ) : (split d s).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [split]
  | cons a s ih =>
    simp only [split, cons_bind, sum_add, sum_cons] at ih ⊢
    rw [ih, pieces_sum hd]

theorem split_of_not_dvd {s : Multiset ℕ} (hs : ∀ a ∈ s, ¬ d ∣ a) : split d s = s := by
  induction s using Multiset.induction_on with
  | empty => simp [split]
  | cons a s ih =>
    have h := ih (fun b hb => hs b (mem_cons_of_mem hb))
    simp only [split, cons_bind] at h ⊢
    rw [h, pieces_of_not_dvd (hs a (mem_cons_self a s)), singleton_add]

/-- Splitting is invariant under merging. -/
theorem split_step (hd : 1 < d) {s t : Multiset ℕ} (h : MergeStep d s t) :
    split d s = split d t := by
  cases h with
  | merge a r ha =>
    have hr : ∀ k : ℕ, (replicate k a).bind (pieces d) = k • pieces d a := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [replicate_succ, cons_bind, ih, succ_nsmul']
    simp only [split, add_bind, cons_bind, hr, pieces_mul hd ha]

theorem split_mergesTo (hd : 1 < d) {s t : Multiset ℕ} (h : MergesTo d s t) :
    split d s = split d t := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (split_step hd h)

/-! ### Merging -/

theorem step_sum {s t : Multiset ℕ} (h : MergeStep d s t) : t.sum = s.sum := by
  cases h; simp

theorem mergesTo_sum {s t : Multiset ℕ} (h : MergesTo d s t) : t.sum = s.sum := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact (step_sum h).trans ih

theorem step_pos (hd : 1 < d) {s t : Multiset ℕ} (h : MergeStep d s t)
    (hs : ∀ a ∈ s, 0 < a) : ∀ a ∈ t, 0 < a := by
  cases h with
  | merge a r ha =>
    intro b hb
    rcases mem_cons.mp hb with rfl | hb
    · exact Nat.mul_pos (by omega) ha
    · exact hs b (mem_add.mpr (Or.inr hb))

theorem mergesTo_pos (hd : 1 < d) {s t : Multiset ℕ} (h : MergesTo d s t)
    (hs : ∀ a ∈ s, 0 < a) : ∀ a ∈ t, 0 < a := by
  induction h with
  | refl => exact hs
  | tail _ h ih => exact step_pos hd h ih

/-- Each step lowers the number of parts, so merging always terminates. -/
theorem step_card (hd : 1 < d) {s t : Multiset ℕ} (h : MergeStep d s t) :
    t.card < s.card := by
  cases h; simp; omega

theorem step_add {s t : Multiset ℕ} (h : MergeStep d s t) (u : Multiset ℕ) :
    MergeStep d (s + u) (t + u) := by
  cases h with
  | merge a r ha =>
    rw [add_assoc, cons_add]
    exact .merge a (r + u) ha

theorem mergesTo_add_right {s t : Multiset ℕ} (h : MergesTo d s t) (u : Multiset ℕ) :
    MergesTo d (s + u) (t + u) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (step_add h u)

theorem mergesTo_add {s t u v : Multiset ℕ} (h : MergesTo d s t) (h' : MergesTo d u v) :
    MergesTo d (s + u) (t + v) := by
  refine (mergesTo_add_right h u).trans ?_
  rw [add_comm t u, add_comm t v]
  exact mergesTo_add_right h' t

theorem mergesTo_nsmul {s t : Multiset ℕ} (h : MergesTo d s t) (k : ℕ) :
    MergesTo d (k • s) (k • t) := by
  induction k with
  | zero => simp only [zero_nsmul]; exact .refl
  | succ k ih => rw [succ_nsmul, succ_nsmul]; exact mergesTo_add ih h

theorem pieces_mergesTo (hd : 1 < d) (x : ℕ) : MergesTo d (pieces d x) {x} := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases h : 0 < x ∧ d ∣ x
    · obtain ⟨hx, a, rfl⟩ := h
      have ha : 0 < a := Nat.pos_of_mul_pos_left hx
      rw [pieces_mul hd ha]
      refine (mergesTo_nsmul (ih a (lt_mul hd ha)) d).tail ?_
      rw [nsmul_singleton]
      simpa using MergeStep.merge (d := d) a 0 ha
    · rw [pieces, dif_neg (fun h' => h h'.2)]

/-- The split parts can be merged back. -/
theorem split_mergesTo_self (hd : 1 < d) (s : Multiset ℕ) : MergesTo d (split d s) s := by
  induction s using Multiset.induction_on with
  | empty => simp only [split, zero_bind]; exact .refl
  | cons a s ih =>
    rw [split, cons_bind, ← singleton_add a s]
    exact mergesTo_add (pieces_mergesTo hd a) ih

/-- Two different merging steps commute. -/
theorem diamond {s t u : Multiset ℕ} (ht : MergeStep d s t) (hu : MergeStep d s u) :
    t = u ∨ ∃ v, MergeStep d t v ∧ MergeStep d u v := by
  obtain ⟨a, r, ha⟩ := ht
  generalize hs : replicate d a + r = s at hu
  obtain ⟨b, q, hb⟩ := hu
  by_cases hab : a = b
  · subst hab
    exact Or.inl (by rw [add_left_cancel hs])
  · right
    have hle : replicate d b ≤ r := by
      rw [← le_count_iff_replicate_le]
      have h := congrArg (count b) hs
      simp only [count_add, count_replicate, if_neg hab, if_true] at h
      omega
    obtain ⟨w, rfl⟩ := Multiset.le_iff_exists_add.mp hle
    have hq : q = replicate d a + w := by
      apply add_left_cancel (a := replicate d b)
      rw [← hs]; exact add_left_comm _ _ _
    subst hq
    refine ⟨(d * a) ::ₘ (d * b) ::ₘ w, ?_, ?_⟩
    · rw [← add_cons, cons_swap]
      have := MergeStep.merge (d := d) b ((d * a) ::ₘ w) hb
      exact this
    · rw [← add_cons]
      exact MergeStep.merge a ((d * b) ::ₘ w) ha

theorem reduced_no_step {s t : Multiset ℕ} (hd : 1 < d) (hs : Reduced d s) :
    ¬ MergeStep d s t := by
  intro h
  cases h with
  | merge a r ha =>
    have := hs a (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨by omega, rfl⟩)))
    simp only [count_add, count_replicate_self] at this
    omega

theorem reduced_mergesTo {s t : Multiset ℕ} (hd : 1 < d) (hs : Reduced d s)
    (h : MergesTo d s t) : t = s := by
  rcases h.cases_head with h | ⟨u, h, _⟩
  · exact h.symm
  · exact (reduced_no_step hd hs h).elim

/-- The result does not depend on the order of merging. -/
theorem reduced_unique (hd : 1 < d) {s t u : Multiset ℕ} (ht : MergesTo d s t)
    (hu : MergesTo d s u) (rt : Reduced d t) (ru : Reduced d u) : t = u := by
  obtain ⟨v, htv, huv⟩ := church_rosser (fun a b c hb hc => by
    rcases diamond hb hc with rfl | ⟨v, h, h'⟩
    · exact ⟨b, .refl, .refl⟩
    · exact ⟨v, .single h, .single h'⟩) ht hu
  exact (reduced_mergesTo hd rt htv).symm.trans (reduced_mergesTo hd ru huv)

theorem exists_reduced (hd : 1 < d) (s : Multiset ℕ) (hs : ∀ a ∈ s, 0 < a) :
    ∃ t, MergesTo d s t ∧ Reduced d t := by
  induction hc : s.card using Nat.strong_induction_on generalizing s with
  | _ c ih =>
    by_cases h : Reduced d s
    · exact ⟨s, .refl, h⟩
    · simp only [Reduced, not_forall, not_lt] at h
      obtain ⟨a, ha, hca⟩ := h
      obtain ⟨r, rfl⟩ := Multiset.le_iff_exists_add.mp (le_count_iff_replicate_le.mp hca)
      have st := MergeStep.merge (d := d) a r (hs a ha)
      obtain ⟨t, ht, hr⟩ := ih _ (hc ▸ step_card hd st) _ (step_pos hd st hs) rfl
      exact ⟨t, .head st ht, hr⟩

/-! ### The maps on partitions of `n` -/

theorem exists_mergePartition (hd : 1 < d) {n : ℕ} (p : n.Partition) :
    ∃ q : n.Partition, MergesTo d p.parts q.parts ∧ Reduced d q.parts := by
  obtain ⟨t, ht, hr⟩ := exists_reduced hd p.parts (fun _ h => p.parts_pos h)
  exact ⟨⟨t, fun {a} h => mergesTo_pos hd ht (fun _ h => p.parts_pos h) a h,
    (mergesTo_sum ht).trans p.parts_sum⟩, ht, hr⟩

/-- The merging map: merge until no part occurs `d` times. -/
noncomputable def mergeMap (hd : 1 < d) {n : ℕ} (p : n.Partition) : n.Partition :=
  (exists_mergePartition hd p).choose

theorem mergeMap_mergesTo (hd : 1 < d) {n : ℕ} (p : n.Partition) :
    MergesTo d p.parts (mergeMap hd p).parts := (exists_mergePartition hd p).choose_spec.1

theorem mergeMap_reduced (hd : 1 < d) {n : ℕ} (p : n.Partition) :
    Reduced d (mergeMap hd p).parts := (exists_mergePartition hd p).choose_spec.2

/-- The splitting map. -/
def splitMap (hd : 1 < d) {n : ℕ} (p : n.Partition) : n.Partition where
  parts := split d p.parts
  parts_pos := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := mem_bind.mp hy
    exact (pieces_mem hd x (p.parts_pos hx) y hy).1
  parts_sum := (split_sum hd _).trans p.parts_sum

theorem splitMap_not_dvd (hd : 1 < d) {n : ℕ} (p : n.Partition) :
    ∀ y ∈ (splitMap hd p).parts, ¬ d ∣ y := by
  intro y hy
  obtain ⟨x, hx, hy⟩ := mem_bind.mp hy
  exact (pieces_mem hd x (p.parts_pos hx) y hy).2

theorem split_merge (hd : 1 < d) {n : ℕ} (p : n.Partition)
    (hp : ∀ a ∈ p.parts, ¬ d ∣ a) : splitMap hd (mergeMap hd p) = p := by
  apply Nat.Partition.ext
  exact (split_mergesTo hd (mergeMap_mergesTo hd p)).symm.trans (split_of_not_dvd hp)

theorem merge_split (hd : 1 < d) {n : ℕ} (q : n.Partition) (hq : Reduced d q.parts) :
    mergeMap hd (splitMap hd q) = q := by
  apply Nat.Partition.ext
  exact reduced_unique hd (mergeMap_mergesTo hd _) (split_mergesTo_self hd q.parts)
    (mergeMap_reduced hd _) hq

/-- The merging map is a bijection from partitions with no part divisible by `d`
onto partitions with no part repeated `d` or more times. -/
theorem mergeMap_bijOn (hd : 1 < d) (n : ℕ) :
    Set.BijOn (mergeMap hd) (Nat.Partition.restricted n (fun x => ¬ d ∣ x) : Set n.Partition)
      (Nat.Partition.countRestricted n d) := by
  have h1 : ∀ p : n.Partition, p ∈ (Nat.Partition.restricted n (fun x => ¬ d ∣ x) :
      Set n.Partition) ↔ ∀ a ∈ p.parts, ¬ d ∣ a := by simp [Nat.Partition.restricted]
  have h2 : ∀ p : n.Partition, p ∈ (Nat.Partition.countRestricted n d : Set n.Partition) ↔
      Reduced d p.parts := by simp [Nat.Partition.countRestricted, Reduced]
  refine ⟨fun p _ => (h2 _).mpr (mergeMap_reduced hd p), ?_, ?_⟩
  · intro p hp q hq h
    rw [← split_merge hd p ((h1 p).mp hp), h, split_merge hd q ((h1 q).mp hq)]
  · intro q hq
    exact ⟨splitMap hd q, (h1 _).mpr (splitMap_not_dvd hd q), merge_split hd q ((h2 q).mp hq)⟩

theorem card_eq (hd : 1 < d) (n : ℕ) :
    (Nat.Partition.restricted n (fun x => ¬ d ∣ x)).card =
      (Nat.Partition.countRestricted n d).card :=
  Finset.card_nbij (mergeMap hd) (mergeMap_bijOn hd n).mapsTo (mergeMap_bijOn hd n).injOn
    (mergeMap_bijOn hd n).surjOn

theorem odds_eq (n : ℕ) :
    Nat.Partition.odds n = Nat.Partition.restricted n (fun x => ¬ 2 ∣ x) := by
  ext p; simp [Nat.Partition.odds, Nat.Partition.restricted, even_iff_two_dvd]

/-- Full statement: for every `d ≥ 2` and `n`, merging in any order has one
well-defined outcome, it is a bijection with inverse the splitting map, and hence the
two families are equinumerous. -/
def GeneralClaim : Prop :=
  ∀ (d : ℕ) (hd : 1 < d) (n : ℕ),
    (∀ p : n.Partition, MergesTo d p.parts (mergeMap hd p).parts ∧
      Reduced d (mergeMap hd p).parts ∧
      ∀ t, MergesTo d p.parts t → Reduced d t → t = (mergeMap hd p).parts) ∧
    Set.BijOn (mergeMap hd) (Nat.Partition.restricted n (fun x => ¬ d ∣ x) : Set n.Partition)
      (Nat.Partition.countRestricted n d) ∧
    (∀ p ∈ Nat.Partition.restricted n (fun x => ¬ d ∣ x), splitMap hd (mergeMap hd p) = p) ∧
    (∀ q ∈ Nat.Partition.countRestricted n d, mergeMap hd (splitMap hd q) = q) ∧
    (Nat.Partition.restricted n (fun x => ¬ d ∣ x)).card =
      (Nat.Partition.countRestricted n d).card

/-- The case named in the source: odd parts and distinct parts. -/
def OddDistinctClaim : Prop :=
  ∀ n : ℕ,
    Set.BijOn (mergeMap one_lt_two) (Nat.Partition.odds n : Set n.Partition)
      (Nat.Partition.distincts n) ∧
    (Nat.Partition.odds n).card = (Nat.Partition.distincts n).card

theorem general_claim : GeneralClaim := by
  intro d hd n
  refine ⟨fun p => ⟨mergeMap_mergesTo hd p, mergeMap_reduced hd p, fun t ht hr =>
    reduced_unique hd ht (mergeMap_mergesTo hd p) hr (mergeMap_reduced hd p)⟩,
    mergeMap_bijOn hd n, ?_, ?_, card_eq hd n⟩
  · intro p hp
    exact split_merge hd p (by simpa [Nat.Partition.restricted] using hp)
  · intro q hq
    exact merge_split hd q (by simpa [Nat.Partition.countRestricted, Reduced] using hq)

theorem odd_distinct_claim : OddDistinctClaim := by
  intro n
  rw [odds_eq, ← Nat.Partition.countRestricted_two]
  exact ⟨mergeMap_bijOn one_lt_two n, card_eq one_lt_two n⟩

theorem conjecture_7289_true : GeneralClaim ∧ OddDistinctClaim :=
  ⟨general_claim, odd_distinct_claim⟩

end Conjecture7289
