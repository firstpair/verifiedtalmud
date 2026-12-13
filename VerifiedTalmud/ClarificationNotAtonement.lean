import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 26a:15-16. Abaye notes another human knower. Rava distinguishes investigation from expiation in the doubtful case.
MODEL: Compare the two independent objections to dispensing with an offering after Yom Kippur. These address separate premises.
-/
namespace Talmud.ClarificationNotAtonement
open Catalog

def test (v : Person) (humanKnows inquiry : Prop) := v=«abaye» ∧ humanKnows ∨ v=«rava» ∧ inquiry

theorem criterion (h i : Prop) :
    (test «abaye» h i ∨ test «rava» h i) ∧ ¬(test «abaye» h i ∧ test «rava» h i) ↔ (h ↔ ¬i) := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (h i : Prop) :
    (test «abaye» h i ∨ test «rava» h i) ∧ ¬test «abaye» h False ↔ ¬h ∧ i := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.ClarificationNotAtonement
