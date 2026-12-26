"""Print the Lean certificate for the seven distinct cycles in the table."""
cycles=[[(int(x[0])-1,int(x[1])-1) for x in row.split()] for row in ['14 25 36','13 25 46 15 26','13 24 35 14 26','15 36 24 35 46','14 26 15 46 35','13 24 35 46 25','13 24 36 15 26']]
print('''import Compare3966
namespace Graph3966
open Planar3966
private theorem patterns : ∀ a0 a1 a2 a3 a4 a5 : Bool,
    a0.toNat + a1.toNat + a2.toNat + a3.toNat + a4.toNat + a5.toNat = 3 →
    '''+' ∨\n    '.join('('+' ∧ '.join(f'a{i} ≠ a{j}' for i,j in s)+')' for s in cycles)+' := by intro a b c d e f; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide')
for k in [3,5]:
 print(f'private theorem odd{k} : ∀ '+' '.join(f'x{i}' for i in range(k))+' : Fin 2,')
 print('    '+' → '.join(f'x{i} ≠ x{(i+1)%k}' for i in range(k))+' → False := by '+('intro a b c d e; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> ' if k == 5 else '')+'decide')
print('''theorem bipartite_lower : ¬ Fits K33 6 2 := by
  rintro ⟨o,p,h⟩
  let f : Bool × Fin 3 → ℕ := fun x => x.1.toNat
  have hs : (∑ i, f (o i)) = 3 := (o.sum_comp f).trans (by decide)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one] at hs
  simp only [← Nat.add_assoc] at hs''')
print('  rcases patterns '+' '.join(f'(o {i}).1' for i in range(6))+' hs with')
print('    '+' |\n    '.join('⟨'+','.join(f'h{i}' for i in range(len(s)))+'⟩' for s in cycles))
for s in cycles:
 k=len(s)
 print(f'  · exact odd{k} '+' '.join(f'(p {i} {j})' for i,j in s))
 for i in range(k):
  j=(i+1)%k
  flip=s[i]>s[j]
  if flip:i,j=j,i
  (a,c),(b,d)=s[i],s[j]
  print(f'      (h {a} {b} {c} {d} (by decide) (by decide) (by decide) h{i} h{j})'+('.symm' if flip else ''))
print('''theorem comparison : LeastOrder K5 ∧ ThreePages K33 6 ∧ ¬ LeastOrder K33 :=
  ⟨minimum, ⟨bipartite_upper,bipartite_lower⟩,counterexample⟩
#print axioms comparison
end Graph3966''')
