import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 3b:13. Rabbi Yehuda invokes a corrective positive duty, while Rabbi Yaakov invokes the absence of an act.
MODEL: Test the two proposed exemption grounds separately. Leave the bare Yaakov unidentified.
-/
namespace Talmud.LeftoverRationales
open Catalog

def test (v : Person) (corrective act : Prop) := v=«rabbi-yehudah-b-ilai» ∧ corrective ∧ (act → corrective)

theorem criterion (c a : Prop) :
    (test «rabbi-yehudah-b-ilai» c a ↔ ¬a) ↔ ¬(c ↔ a) := by
  simp [test] at * <;> grind

theorem boundary (c a : Prop) :
    (test «rabbi-yehudah-b-ilai» c a ∧ a) ∨ (¬test «rabbi-yehudah-b-ilai» c a ∧ ¬a) ↔ (c ↔ a) := by
  simp [test] at * <;> grind

end Talmud.LeftoverRationales
