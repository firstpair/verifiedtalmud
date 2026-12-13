import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 7:2:3. Rabbi Eleazar answers the burn comparison by invoking repetition of the fire-roasting requirement.
MODEL: Test the explanation as a sufficient textual ground for indispensability only. The single wording is shared, r marks repetition, and e indicates exclusion of other means. Keep other possible grounds open.
-/
namespace Talmud.RepeatedFireRequirement
open Catalog

def test (v : Person) (r e : Prop) := v=«rabbi-elazar-b-pedat» ∧ ((r → e))

theorem criterion (r : Prop) :
    test «rabbi-elazar-b-pedat» r False ∧ test «rabbi-elazar-b-pedat» r True ↔ ¬r := by
  simp [test] at * <;> grind

theorem boundary (e f : Prop) (q : test «rabbi-elazar-b-pedat» True e) :
    ¬(e ↔ f) ↔ ¬f := by
  simp [test] at * <;> grind

end Talmud.RepeatedFireRequirement
