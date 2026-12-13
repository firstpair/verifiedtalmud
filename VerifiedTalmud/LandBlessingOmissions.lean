import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 1:6:7. Joshua ben Levi requires repetition for omitted Torah and Rabbi is cited for omitted covenant or Davidic monarchy.
MODEL: Compare the specified grounds for repetition separately, holding other defects absent.
-/
namespace Talmud.LandBlessingOmissions
open Catalog

def test (v : Person) (torah covenant monarchy : Prop) := v=«rabbi-yehoshua-b-levi» ∧ ¬torah ∨ v=«rabi» ∧ (¬covenant ∨ ¬monarchy)

theorem criterion (t c m : Prop) :
    ¬test «rabbi-yehoshua-b-levi» t c m ∧ ¬test «rabi» t c m ↔ t ∧ c ∧ m := by
  simp [test,«rabbi-yehoshua-b-levi»,«rabi»] at * <;> grind

theorem boundary (t c m : Prop) :
    test «rabbi-yehoshua-b-levi» t c m ∧ ¬test «rabi» t c m ↔ ¬t ∧ c ∧ m := by
  simp [test,«rabbi-yehoshua-b-levi»,«rabi»] at * <;> grind

end Talmud.LandBlessingOmissions
