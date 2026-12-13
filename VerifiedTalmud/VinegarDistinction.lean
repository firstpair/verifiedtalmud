import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 111a:5-8. Abaye distinguishes spitting from swallowing. Rava initially distinguishes swallowing before and after dipping.
MODEL: Compare the initial explanations only. The Gemara raises a retraction, so these are not final rulings.
-/
namespace Talmud.VinegarDistinction
open Catalog

def test (v : Person) (swallows beforeDip : Prop) := swallows ∧ (v=«abaye» ∨ beforeDip)

theorem difference (s b : Prop) :
    (test «abaye» s b ∧ ¬test «rava» s b) ↔ s ∧ ¬b := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem uniformity (s : Prop) :
    ((test «abaye» s True ↔ test «abaye» s False) ∧ (test «rava» s True ↔ test «rava» s False)) ↔ ¬s := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.VinegarDistinction
