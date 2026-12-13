import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 53b:12. Zeira stopped searching after hearing Rav’s teaching but continued blessing on encountering a flame.
MODEL: Compare opportunities to bless before and after the change, assuming the same opportunities on each route.
-/
namespace Talmud.ZeiraFlameSearch
open Catalog

def test (v : Person) (encounter searchSuccess later : Prop) := v=«rav-zera» ∧ (encounter ∨ ¬later ∧ searchSuccess)

theorem criterion (e s : Prop) :
    test «rav-zera» e s False ∧ ¬test «rav-zera» e s True ↔ ¬e ∧ s := by
  simp [test] at * <;> grind

theorem boundary (e s : Prop) :
    test «rav-zera» e s True ↔ test «rav-zera» e False False := by
  simp [test] at * <;> grind

end Talmud.ZeiraFlameSearch
