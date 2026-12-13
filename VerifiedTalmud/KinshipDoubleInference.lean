import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 9:1:7. Rav argues separately from granddaughter to daughter for prohibition and for the associated consequence.
MODEL: Test the two parallel implications without adding their converses. The first pair is the starting case and the second pair the inferred case.
-/
namespace Talmud.KinshipDoubleInference
open Catalog

def test (v : Person) (a b c d : Prop) := v=«rav» ∧ ((a → c) ∧ (b → d))

theorem criterion (a b c d : Prop) (h : test «rav» a b c d) (q : c) (k : ¬d) :
    ¬b ∧ test «rav» True b c d := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Prop) (q : test «rav» a b c d) :
    test «rav» c d a b ↔ (a ↔ c) ∧ (b ↔ d) := by
  simp [test] at * <;> grind

end Talmud.KinshipDoubleInference
