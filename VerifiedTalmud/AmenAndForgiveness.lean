import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 119b:5. Joshua ben Levi associates wholehearted response with reversal of judgment. Yoḥanan extends forgiveness even to the stated exceptional case.
MODEL: Test sufficient conditions only, keeping forgiveness distinct from judgment reversal and not asserting any theological converse.
-/
namespace Talmud.AmenAndForgiveness
open Catalog

def test (v : Person) (response exceptional reversal forgiveness : Prop) := (v=«rabbi-yehoshua-b-levi» ∧ (response → reversal)) ∨ (v=«rabbi-yochanan-b-napacha» ∧ (response ∧ exceptional → forgiveness))

theorem criterion (r e a f : Prop) (h : test «rabbi-yehoshua-b-levi» r e a f) (k : test «rabbi-yochanan-b-napacha» r e a f) (x : r) :
    a ∧ (¬f → ¬e) := by
  simp [test,«rabbi-yehoshua-b-levi»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary :
    test «rabbi-yehoshua-b-levi» False True True True ∧ test «rabbi-yochanan-b-napacha» False True True True := by
  simp [test,«rabbi-yehoshua-b-levi»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.AmenAndForgiveness
