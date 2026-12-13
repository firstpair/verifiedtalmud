import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 7:7:5. Ḥisda’s distinction is followed by the explanation that straw left in place can be like earth and earth to be removed like straw.
MODEL: Compare a material-only test with classification by intended removal. Limit to the two materials in the examples.
-/
namespace Talmud.StrawAndEarthStatus
open Catalog

def test (v : Person) (intentionRule straw remove : Prop) := v=«rav-chisda» ∧ (intentionRule ∧ remove ∨ ¬intentionRule ∧ straw)

theorem criterion (s r : Prop) :
    test «rav-chisda» False s r ∧ ¬test «rav-chisda» True s r ↔ s ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (s r : Prop) :
    test «rav-chisda» True s r ∧ ¬test «rav-chisda» False s r ↔ ¬s ∧ r := by
  simp [test] at * <;> grind

end Talmud.StrawAndEarthStatus
