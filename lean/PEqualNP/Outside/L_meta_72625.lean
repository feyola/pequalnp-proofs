import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72625

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.or, [20, 19]⟩], 21⟩

lemma witness_monotone : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_72625

theorem PEqualNP.Outside.L_meta_72625 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495852 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_72625.witness, PEqualNP.Outside.L_meta_72625.witness_monotone,
    by decide, by decide, by decide⟩
