import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 12a:10-13. Abaye and Rava infer the precaution after atonement from two cases of grazing and sale.
MODEL: For each surplus animal, assume that absent the precaution or an independent impediment direct offering would be available. Hold fixed the observed absence of this route. A common precaution is the proposed explanation.
-/
namespace Talmud.SubstituteGoatArgument
open Catalog

def test (v w : Person) (g p q : Prop) := v=«abaye» ∧ w=«rava» ∧ ((g ∨ p) ∧ (g ∨ q))

theorem criterion (p q : Prop) :
    ¬test «abaye» «rava» False p q ↔ ¬p ∨ ¬q := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (p q : Prop) (h : test «abaye» «rava» False p q) :
    ¬test «abaye» «rava» False (¬p) q ∧ ¬test «abaye» «rava» False p (¬q) := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.SubstituteGoatArgument
