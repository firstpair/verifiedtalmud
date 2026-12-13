import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 11a:4-6. Abaye invokes habitual avoidance of new grain. Rava answers the converse challenge by pointing to the searcher’s intention to destroy leaven.
MODEL: Isolate the two proposed reasons for diminished concern. Neither is treated as the other authority’s exhaustive rule.
-/
namespace Talmud.SearchRationale
open Catalog

def test (v : Person) (avoid destroy : Prop) := (v=«abaye» ∧ avoid) ∨ (v=«rava» ∧ destroy)

theorem independent (a d : Prop) :
    test «rava» a d ∧ ¬test «abaye» a d ↔ d ∧ ¬a := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem stable (a d : Prop) :
    (test «abaye» a d ∨ test «rava» a d) ∧ ¬(test «abaye» a d ∧ test «rava» a d) ↔ (a ↔ ¬d) := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.SearchRationale
