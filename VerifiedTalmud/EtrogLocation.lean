import VerifiedTalmud.Catalog
/-! 35b:12–13. CORRECTION Restrict the comparison to a blemish on a minority of the citron. Compare a single site with the two scattered patterns. -/
namespace Talmud.EtrogLocation
open Catalog

inductive Pattern where | one | two | three deriving DecidableEq
def fit (p : Person) (k : Pattern) (tip : Bool) :=
  k = .one ∧ (p = «rav-chisda» ∨ (p = «rava» ∧ tip = false))

theorem exception (k : Pattern) (t : Bool) :
    (fit «rav-chisda» k t ∧ ¬ fit «rava» k t) ↔ k = .one ∧ t = true := by
  cases t <;> simp [fit,show «rava» ≠ «rav-chisda» by decide]

theorem scattered (k : Pattern) :
    (¬fit «rav-chisda» k false ∧ ¬fit «rava» k false) ↔ k = .two ∨ k = .three := by
  cases k <;> simp [fit]

end Talmud.EtrogLocation
