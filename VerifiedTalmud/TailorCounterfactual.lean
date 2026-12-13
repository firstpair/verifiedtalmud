import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 3:5:12. Abba bar Zemina refused. The employer’s later account reversed his announced condition.
MODEL: Represent the stated threat and the retrospective claim as rival predictions on one binary choice, without accepting either as a general rule.
-/
namespace Talmud.TailorCounterfactual
open Catalog

def test (v : Person) (ate announced retrospective : Prop) := v=«rebbi-abba-b-zamina» ∧ (announced ↔ ¬ate) ∧ (retrospective ↔ ate)

theorem criterion (e a r : Prop) (h : test «rebbi-abba-b-zamina» e a r) :
    (a ∨ r) ∧ ¬(a ∧ r) := by
  simp [test] at * <;> grind

theorem boundary (e a r : Prop) (h : test «rebbi-abba-b-zamina» e a r) :
    test «rebbi-abba-b-zamina» (¬e) r a ∧ ¬test «rebbi-abba-b-zamina» (¬e) a r := by
  simp [test] at * <;> grind

end Talmud.TailorCounterfactual
