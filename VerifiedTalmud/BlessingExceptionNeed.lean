import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 1:1:13. Rabbi Elazar’s blessing explanation is needed alongside the comparison with devoted property.
MODEL: Test the proposed permission for accessory parts, with meat excluded by the general comparison. Model the general exclusion g and accessory exception e as independent grounds in this argument.
-/
namespace Talmud.BlessingExceptionNeed
open Catalog

def test (v : Person) (g e a : Prop) := v=«rabbi-elazar-b-pedat» ∧ (¬g ∨ e ∧ a)

theorem criterion (g e : Prop) :
    test «rabbi-elazar-b-pedat» g e True ∧ ¬test «rabbi-elazar-b-pedat» g e False ↔ g ∧ e := by
  simp [test] at * <;> grind

theorem boundary (g a : Prop) (q : ¬test «rabbi-elazar-b-pedat» g False a) :
    test «rabbi-elazar-b-pedat» g True a ↔ a := by
  simp [test] at * <;> grind

end Talmud.BlessingExceptionNeed
