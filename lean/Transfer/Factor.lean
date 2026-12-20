import Transfer.Minimum
import Transfer.Quadratic

/-! A simultaneous row and column factorization by regularization. -/

namespace Pisier.Transfer
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

theorem factor_exists {ι d : Type} [Fintype ι] [Fintype d] [DecidableEq d]
    [Nonempty d] (Z : ι → Matrix d d ℂ) :
    ∃ A B X, Factor Z A B X := by
  apply smooth_limit Z
  intro t ht _
  obtain ⟨U, hU⟩ := regular_min Z ht
  exact smooth_of_min ht Z U hU

end Pisier.Transfer
