import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

open scoped BigOperators

/-- A term with polynomial coefficient and a partial derivative in each argument. -/
structure KeninsKiselevBidifferentialTerm (K : Type) [Field K] (d : ℕ) where
  leftOrder : Fin d →₀ ℕ
  rightOrder : Fin d →₀ ℕ
  coefficient : MvPolynomial (Fin d) K

/-- Ordinary partial derivatives with multiplicities specified by a multi-index. -/
noncomputable def keninsKiselevPartial {K : Type} [Field K] {d : ℕ}
    (α : Fin d →₀ ℕ) : MvPolynomial (Fin d) K →ₗ[K] MvPolynomial (Fin d) K :=
  ((List.finRange d).map fun j => (MvPolynomial.pderiv j).toLinearMap ^ α j).prod

noncomputable def keninsKiselevApply {K : Type} [Field K] {d : ℕ}
    (terms : List (KeninsKiselevBidifferentialTerm K d))
    (p q : MvPolynomial (Fin d) K) : MvPolynomial (Fin d) K :=
  (terms.map fun term =>
    term.coefficient * keninsKiselevPartial term.leftOrder p *
      keninsKiselevPartial term.rightOrder q).sum

/-- The coefficient in braces in equations (56), (57), and (59). -/
def keninsKiselevCoefficient {K : Type} [Field K] {d : ℕ}
    (i : Fin d) (r : ℕ) (n m : Fin d →₀ ℕ) : K :=
  (∏ j ∈ Finset.range r, ((n.degree : K) - ((j + 1 : ℕ) : K))) *
      (∏ j ∈ Finset.range r, ((m i : K) - (j : K))) -
    (∏ j ∈ Finset.range r, ((m.degree : K) - ((j + 1 : ℕ) : K))) *
      (∏ j ∈ Finset.range r, ((n i : K) - (j : K)))

/-- Match the monomial formula after multiplying by the cancelling monomial. -/
def keninsKiselevHasOperator (K : Type) [Field K] {d : ℕ}
    (i : Fin d) (r : ℕ) : Prop :=
  ∃ terms : List (KeninsKiselevBidifferentialTerm K d),
    (∀ p q, keninsKiselevApply terms p q = -(keninsKiselevApply terms q p)) ∧
    ∀ n m,
      MvPolynomial.X i ^ r *
        keninsKiselevApply terms (MvPolynomial.monomial n 1) (MvPolynomial.monomial m 1) =
      MvPolynomial.C (keninsKiselevCoefficient (K := K) i r n m) *
        MvPolynomial.monomial (n + m) 1

/-- The three cases of Open Problem 3 with the first coordinate as in the displayed formulas. -/
def keninsKiselevOperatorQuestion (K : Type) [Field K] : Prop :=
  (∀ d : ℕ, keninsKiselevHasOperator K (0 : Fin (d + 1)) 1) ∧
  keninsKiselevHasOperator K (0 : Fin 2) 2 ∧
  (∀ r : ℕ, 3 ≤ r → keninsKiselevHasOperator K (0 : Fin 2) r)

def wishpool_target_prop : Prop :=
  keninsKiselevOperatorQuestion ℝ ∧ keninsKiselevOperatorQuestion ℂ
