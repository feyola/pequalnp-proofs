import PEqualNP.Defs

open PEqualNP.RiffleRank

theorem PEqualNP.Outside.L_gct_140 : ∀ (F : Type) [Field F], PEqualNP.RiffleRank.RiffleRankLe 6 (PEqualNP.RiffleRank.pairId (Fin 3) F) := by
  intro F _
  let single (i a : Fin 3) : F := if a = i then 1 else 0
  let signed (i b d : Fin 3) : F := if d = i then (if b = i then 1 else -1) else 0
  let pair (i j a : Fin 3) : F := if a = i ∨ a = j then 1 else 0
  let cross (i j b c : Fin 3) : F := if (b = i ∧ c = j) ∨ (b = j ∧ c = i) then 1 else 0
  let A : Fin 6 → Fin 3 → F :=
    ![single 0, single 1, single 2, pair 0 1, pair 0 2, pair 1 2]
  let C : Fin 6 → Fin 3 → Fin 3 → F :=
    ![fun _ => single 0, fun _ => single 1, fun _ => single 2, cross 0 1, cross 0 2, cross 1 2]
  let D : Fin 6 → Fin 3 → Fin 3 → F :=
    ![signed 0, signed 1, signed 2, cross 0 1, cross 0 2, cross 1 2]
  let g (i : Fin 6) (a b c d : Fin 3) : F := A i a * C i b c * D i b d
  refine ⟨g, fun i => ⟨A i, C i, D i, fun _ _ _ _ => rfl⟩, fun a b c d => ?_⟩
  rw [Fin.sum_univ_six]
  simp only [g, A, C, D, Matrix.cons_val]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [single, signed, pair, cross, pairId]
