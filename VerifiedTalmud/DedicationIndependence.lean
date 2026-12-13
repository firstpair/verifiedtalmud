import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 1:1:23. Rabbi Judah and Rabbi Yohanan furnish opposite counterexamples to identifying teruma capacity with dedication.
MODEL: For Rabbi Yohanan test the proposed case where teruma is not available yet voluntary offerings are. No conclusion about compulsory offerings.
-/
namespace Talmud.DedicationIndependence
open Catalog

def test (v : Person) (t d : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ¬t ∧ d ∨ v=«rabbi-yehudah-b-ilai» ∧ t ∧ ¬d

theorem criterion (t d : Prop) :
    (test «rabbi-yochanan-b-napacha» t d ∨ test «rabbi-yehudah-b-ilai» t d) ↔ (t ↔ ¬d) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (t d x y : Prop) (q : test «rabbi-yochanan-b-napacha» t d) (h : test «rabbi-yehudah-b-ilai» x y) :
    ¬((d → t) ∧ (y → x)) ∧ ¬((t → d) ∧ (x → y)) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.DedicationIndependence
