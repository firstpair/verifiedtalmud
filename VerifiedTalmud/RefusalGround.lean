import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 107a:12-13. Rav Ḥisda explains the distinction between the voluntary declaration and automatic bond by consent. The next line challenges its reach.
MODEL: Test the proposed explanation on those two components only, preserving the objection.
-/
namespace Talmud.RefusalGround
open Catalog

def test (v : Person) (consensual removable : Prop) := v=«rav-chisda» ∧ (consensual ↔ removable)

theorem distinguish (a b c d : Prop) (h : test «rav-chisda» a b) (k : test «rav-chisda» c d) :
    (a ↔ c) ↔ (b ↔ d) := by
  simp [test] at * <;> grind

theorem counter (c r : Prop) :
    (¬test «rav-chisda» c r ∧ ¬c) ↔ ¬c ∧ r := by
  simp [test] at * <;> grind

end Talmud.RefusalGround
