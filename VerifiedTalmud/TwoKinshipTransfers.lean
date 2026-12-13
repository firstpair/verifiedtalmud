import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 11:1:8. Rav argues separately from granddaughter to daughter for warning and consequence.
MODEL: Keep the two implications independent rather than deriving a penalty from a warning alone.
-/
namespace Talmud.TwoKinshipTransfers
open Catalog

def test (v : Person) (a b c d : Prop) := v=«rav» ∧ ((a → c) ∧ (b → d))

theorem criterion (a b : Prop) :
    test «rav» a b True False ↔ ¬b := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Prop) (h : test «rav» a b c d) :
    test «rav» c d a b ↔ (a ↔ c) ∧ (b ↔ d) := by
  simp [test] at * <;> grind

end Talmud.TwoKinshipTransfers
