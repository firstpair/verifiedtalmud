import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 5:4:4. Eleazar’s permit for dishes is qualified by customary wine or vinegar use and certain addition.
MODEL: Model availability of the permit, leaving other legal grounds open.
-/
namespace Talmud.SamaritanDishException
open Catalog

def test (v : Person) (wineCustom vinegarCustom certain : Prop) := v=«rabbi-elazar-b-pedat» ∧ ¬(wineCustom ∨ vinegarCustom) ∧ ¬certain

theorem criterion (w v : Prop) :
    test «rabbi-elazar-b-pedat» w v False ∧ ¬test «rabbi-elazar-b-pedat» w v True ↔ ¬w ∧ ¬v := by
  simp [test] at * <;> grind

theorem boundary (w v c : Prop) :
    ¬test «rabbi-elazar-b-pedat» w v c ∧ test «rabbi-elazar-b-pedat» False v c ↔ w ∧ ¬v ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.SamaritanDishException
