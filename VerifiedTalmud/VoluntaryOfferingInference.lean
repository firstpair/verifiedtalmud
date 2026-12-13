import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 8:1:6. Rabbi Eleazar treats the women’s offering as voluntary while the reports distinguish the obligation of matzah.
MODEL: Compare the two stated answers to the matzah question, holding the voluntary offering premise fixed. Test the inference that voluntariness of the offering transfers to matzah. No decision on later harmonization.
-/
namespace Talmud.VoluntaryOfferingInference
open Catalog

def test (v : Person) (m t : Prop) := (v=«rabbi-elazar-b-pedat» ∧ m ∨ v=«rav-zera» ∧ ¬m) ∧ (t → ¬m)

theorem criterion (m t : Prop) :
    (test «rabbi-elazar-b-pedat» m t ∨ test «rav-zera» m t) ↔ ¬(m ∧ t) := by
  simp [test,«rabbi-elazar-b-pedat»,«rav-zera»] at * <;> grind

theorem boundary (m : Prop) :
    test «rabbi-elazar-b-pedat» m False ∧ ¬test «rabbi-elazar-b-pedat» m True ↔ m := by
  simp [test,«rabbi-elazar-b-pedat»,«rav-zera»] at * <;> grind

end Talmud.VoluntaryOfferingInference
