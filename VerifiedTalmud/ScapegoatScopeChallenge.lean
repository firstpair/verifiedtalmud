import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 25b:10-13. Abaye moves the analogy to the scapegoat verse, while Rav Dimi challenges the premise about deliberate offenses.
MODEL: Model an exclusion argument requiring both applicability to the atoning rite in question and restriction of the comparison class to offenses without an offering. The third flag grants the proposed exclusion.
-/
namespace Talmud.ScapegoatScopeChallenge
open Catalog

def test (v w : Person) (d c e : Prop) := v=«abaye» ∧ w=«rav-dimi» ∧ ((d ∧ c → e))

theorem criterion (d c : Prop) :
    test «abaye» «rav-dimi» d c False ∧ ¬test «abaye» «rav-dimi» True c False ↔ ¬d ∧ c := by
  simp [test,«abaye»,«rav-dimi»] at * <;> grind

theorem boundary (d c : Prop) :
    test «abaye» «rav-dimi» d c False ∧ ¬test «abaye» «rav-dimi» d True False ↔ d ∧ ¬c := by
  simp [test,«abaye»,«rav-dimi»] at * <;> grind

end Talmud.ScapegoatScopeChallenge
