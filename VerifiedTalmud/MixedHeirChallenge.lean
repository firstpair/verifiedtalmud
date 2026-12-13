import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 110a:7. Rav Pappa asks Abaye whether the verse could leave both classes out in a mixed family.
MODEL: Use just the son and daughter classes. Compare the proposed exclusive cases against the demand that some represented child class inherit whenever a child exists. The model tests the challenge rather than supplying a final ruling.
-/
namespace Talmud.MixedHeirChallenge
open Catalog

def test (v w : Person) (s d : Prop) := v=«rav-pappa» ∧ w=«abaye» ∧ ((s ∨ d) → (s ∧ ¬d ∨ d ∧ ¬s))

theorem criterion (s d : Prop) :
    ¬test «rav-pappa» «abaye» s d ↔ s ∧ d := by
  simp [test,«rav-pappa»,«abaye»] at * <;> grind

theorem boundary (s d : Prop) :
    test «rav-pappa» «abaye» s d ∧ ¬test «rav-pappa» «abaye» True d ↔ d ∧ ¬s := by
  simp [test,«rav-pappa»,«abaye»] at * <;> grind

end Talmud.MixedHeirChallenge
