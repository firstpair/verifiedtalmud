import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 18b:5-7. Abaye distinguishes swallowing from spitting. Rava initially adds a timing distinction, which the discussion retracts.
MODEL: Compare the initial readings only for permission to sip.
-/
namespace Talmud.DippingDistinction
open Catalog

def test (v : Person) (swallow before : Prop) := swallow ∧ (v=«abaye» ∨ before)

theorem split (s b : Prop) :
    (test «abaye» s b ∧ ¬test «rava» s b) ↔ s ∧ ¬b := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem transfer (s : Prop) :
    (test «rava» s True → test «rava» s False) ↔ ¬s := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.DippingDistinction
