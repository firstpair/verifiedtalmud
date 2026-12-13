import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 46b:6-7. Abaye explains Rabbi Yohanan’s distinction between sukkah and etrog through potential twilight use.
MODEL: Analyze the proposed chain from possible use to twilight designation to the eighth day, with no converse presumed.
-/
namespace Talmud.TwilightCarryover
open Catalog

def test (v w : Person) (u t d : Prop) := v=«abaye» ∧ w=«rabbi-yochanan-b-napacha» ∧ (u → t) ∧ (t → d)

theorem criterion (u t d : Prop) (h : test «abaye» «rabbi-yochanan-b-napacha» u t d) :
    (u → d) ∧ (¬d → ¬u) := by
  simp [test,«abaye»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (t d : Prop) :
    test «abaye» «rabbi-yochanan-b-napacha» False t d ∧ d ↔ d := by
  simp [test,«abaye»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.TwilightCarryover
