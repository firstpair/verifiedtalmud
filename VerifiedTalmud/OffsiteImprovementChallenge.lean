import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 73a:8-9. Rav Avira answers an objection involving three offerings by naming a change in legal status.
MODEL: Assume the challenged liability requires some improvement. Track removal of one disability independently of the remaining restrictions and allow a second possible rationale.
-/
namespace Talmud.OffsiteImprovementChallenge
open Catalog

def test (v : Person) (l r a : Prop) := v=«rav-avira» ∧ ((l → r ∨ a))

theorem criterion (l r a : Prop) (h : test «rav-avira» l r a) (q : l) (s : ¬a) :
    r ∧ ¬test «rav-avira» l False a := by
  simp [test] at * <;> grind

theorem boundary (l a : Prop) :
    test «rav-avira» l True a ∧ ¬test «rav-avira» l False a ↔ l ∧ ¬a := by
  simp [test] at * <;> grind

end Talmud.OffsiteImprovementChallenge
