import Mathlib.Algebra.MvPolynomial.Funext
import PEqualNP.Defs

open scoped BigOperators

theorem PEqualNP.Outside.L_gct_165 :
    ∀ (d q : ℕ) (l : Fin d → Fin 3 × Fin q → ℂ),
      (∀ (ε : ℂ) (u : Fin d → ℂ),
        ∑ j, (ε + ∑ k, u k * l k (0, j)) * (ε + ∑ k, u k * l k (1, j)) *
          (ε + ∑ k, u k * l k (2, j)) = (q : ℂ) * ε ^ 3) →
      ∀ (S : Type) [CommRing S] [Algebra ℂ S] (ε : S) (u : Fin d → S),
        ∑ j, (ε + ∑ k, algebraMap ℂ S (l k (0, j)) * u k) *
          (ε + ∑ k, algebraMap ℂ S (l k (1, j)) * u k) *
          (ε + ∑ k, algebraMap ℂ S (l k (2, j)) * u k) = (q : S) * ε ^ 3 := by
  classical
  intro d q l h S _ _ ε u
  let x : MvPolynomial (Option (Fin d)) ℂ := MvPolynomial.X none
  let linear (i : Fin 3) (j : Fin q) : MvPolynomial (Option (Fin d)) ℂ :=
    x + ∑ k, MvPolynomial.C (l k (i, j)) * MvPolynomial.X (some k)
  let lhs := ∑ j, linear 0 j * linear 1 j * linear 2 j
  let rhs := (q : MvPolynomial (Option (Fin d)) ℂ) * x ^ 3
  have identity : lhs = rhs := by
    apply MvPolynomial.funext
    intro v
    simpa only [lhs, rhs, linear, x, map_sum, map_add, map_mul, map_pow, map_natCast,
      MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm] using
      h (v none) (fun k => v (some k))
  have evaluated :=
    congrArg (MvPolynomial.eval₂Hom (algebraMap ℂ S) (fun v => v.elim ε u)) identity
  simpa only [lhs, rhs, linear, x, map_sum, map_add, map_mul, map_pow, map_natCast,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Option.elim] using evaluated
