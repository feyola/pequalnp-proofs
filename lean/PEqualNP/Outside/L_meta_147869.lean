import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_147869

private def circuit : Circuit :=
  ⟨[⟨.and, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 2]⟩], 9⟩

private lemma checkRows : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool,
    circuit.eval [b₀, b₁, b₂, b₃, b₄, b₅] =
      (17361652519372782330 : ℕ).testBit
        ((if b₀ then 1 else 0) + ((if b₁ then 2 else 0) + ((if b₂ then 4 else 0) +
          ((if b₃ then 8 else 0) + ((if b₄ then 16 else 0) + (if b₅ then 32 else 0)))))) := by
  decide

end PEqualNP.Outside.L_meta_147869

theorem PEqualNP.Outside.L_meta_147869 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361652519372782330 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨L_meta_147869.circuit, ?_, by decide, ?_⟩
  · intro g hg
    simp [L_meta_147869.circuit] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · intro x
    simp only [tableIndex, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      List.ofFn_succ, List.ofFn_zero]
    exact L_meta_147869.checkRows (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
