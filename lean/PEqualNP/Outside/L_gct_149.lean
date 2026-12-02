import PEqualNP.Defs

open scoped BigOperators

namespace PEqualNP.Outside.L_gct_149

private lemma digit_sum_div (m : ℕ) :
    (Nat.digits 2 m).sum = m % 2 + (Nat.digits 2 (m / 2)).sum := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hm, List.sum_cons]

private lemma digit_sum_succ_le (m : ℕ) :
    (Nat.digits 2 (m + 1)).sum ≤ (Nat.digits 2 m).sum + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [digit_sum_div (m + 1), digit_sum_div m]
    by_cases hm : m % 2 = 0
    · have hdiv : (m + 1) / 2 = m / 2 := by omega
      have hmod : (m + 1) % 2 = 1 := by omega
      rw [hdiv, hmod, hm, zero_add, Nat.add_comm 1]
    · have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
      have hmod : (m + 1) % 2 = 0 := by omega
      have ih' := ih (m / 2) (by omega)
      rw [hdiv, hmod, zero_add]
      omega

private lemma digit_sum_double_add_le (m a : ℕ) :
    (Nat.digits 2 (2 * m + a)).sum ≤ (Nat.digits 2 m).sum + a := by
  induction a with
  | zero =>
    simp only [add_zero]
    rw [digit_sum_div (2 * m)]
    simp
  | succ a ih =>
    exact (digit_sum_succ_le (2 * m + a)).trans (Nat.add_le_add_right ih 1)

private lemma digit_sum_weighted_le (n : ℕ) (α : Fin n → ℕ) :
    (Nat.digits 2 (∑ j, α j * 2 ^ (j : ℕ))).sum ≤ ∑ j, α j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hshift :
        (∑ j : Fin n, α j.succ * 2 ^ (j.succ : ℕ)) =
          2 * ∑ j : Fin n, α j.succ * 2 ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fin.val_succ, pow_succ]
      ac_rfl
    rw [hshift]
    simp only [Fin.val_zero, pow_zero, mul_one]
    rw [add_comm (α 0) (2 * _), add_comm (α 0) (∑ j : Fin n, α j.succ)]
    exact (digit_sum_double_add_le _ _).trans (Nat.add_le_add_right (ih _) _)

end PEqualNP.Outside.L_gct_149

theorem PEqualNP.Outside.L_gct_149 :
    ∀ (n : ℕ) (α : Fin n → ℕ), (Nat.digits 2 (∑ j, α j * 2 ^ (j : ℕ))).sum ≤ ∑ j, α j ∧ 2 * ∑ j, α j * 2 ^ (j : ℕ) ≤ (∑ j, α j) * 2 ^ n := by
  intro n α
  refine ⟨L_gct_149.digit_sum_weighted_le n α, ?_⟩
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  calc
    2 * (α j * 2 ^ (j : ℕ)) = α j * 2 ^ ((j : ℕ) + 1) := by
      rw [pow_succ]
      ac_rfl
    _ ≤ α j * 2 ^ n :=
      Nat.mul_le_mul_left _ (pow_le_pow_right' (by decide : (1 : ℕ) ≤ 2)
        (Nat.succ_le_of_lt j.isLt))
