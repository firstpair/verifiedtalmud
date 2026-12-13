import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 46b:6-7. Rav Pappa invokes Rabbi Akiva against a universal reading of Rava’s preference for the stringent inference.
MODEL: Represent competing arguments and the use of leniency. No resolution of later distinctions.
-/
namespace Talmud.LeniencyChallenge
open Catalog

def test (v : Person) (rival lenient : Prop) := if v=«rava» then rival → ¬lenient else (v=«rav-pappa» ∨ v=«rabbi-akiva») ∧ rival ∧ lenient

theorem counter (r l : Prop) :
    test «rav-pappa» r l ↔ ¬test «rava» r l := by
  simp [test,«rava»,«rav-pappa»,«rabbi-akiva»] at * <;> grind

theorem scope (r l : Prop) (h : test «rabbi-akiva» r l) :
    ¬test «rava» r l ∧ test «rava» False l := by
  simp [test,«rava»,«rav-pappa»,«rabbi-akiva»] at * <;> grind

end Talmud.LeniencyChallenge
