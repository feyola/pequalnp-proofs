import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68480

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [6, 10]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [15, 8]⟩,
    ⟨.or, [16, 10]⟩,
    ⟨.or, [16, 7]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.and, [1, 15]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.and, [3, 17]⟩,
    ⟨.and, [4, 18]⟩,
    ⟨.and, [5, 14]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.or, [21, 22]⟩,
    ⟨.or, [23, 24]⟩,
    ⟨.or, [25, 26]⟩,
    ⟨.or, [28, 27]⟩], 29⟩

theorem basis : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

end PEqualNP.Outside.L_meta_68480

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_68480 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27511883859 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_68480.witness, PEqualNP.Outside.L_meta_68480.basis, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide
  · decide +kernel
