import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 80a:4. Rav Yitzhak bar Yosef transmits Rabbi Yohanan’s three cases of required loaves.
MODEL: Let o select offspring, m an obligatory source and b before atonement. Restrict replacements to voluntary offerings as in the report. False outside that domain makes no ruling.
-/
namespace Talmud.ThanksOfferingTimingMatrix
open Catalog

def test (v w : Person) (o m b : Prop) := v=«rav-yitzhak-b-yosef» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((¬o ∧ ¬m) ∨ (o ∧ m ∧ b))

theorem criterion (o m : Prop) :
    test «rav-yitzhak-b-yosef» «rabbi-yochanan-b-napacha» o m True ∧ ¬test «rav-yitzhak-b-yosef» «rabbi-yochanan-b-napacha» o m False ↔ o ∧ m := by
  simp [test,«rav-yitzhak-b-yosef»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (o b : Prop) :
    test «rav-yitzhak-b-yosef» «rabbi-yochanan-b-napacha» o False b ∨ test «rav-yitzhak-b-yosef» «rabbi-yochanan-b-napacha» o True b ↔ ¬o ∨ b := by
  simp [test,«rav-yitzhak-b-yosef»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.ThanksOfferingTimingMatrix
