import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 2:2:4. Rabbi Yehoshua makes overnight lodging decisive. The reply distinguishes regular attendance and interprets the peddler’s lodging as home.
MODEL: Test the distinction with home as an independent endpoint for the comparison, without ruling on all travel.
-/
namespace Talmud.TravelerLodgingLimits
open Catalog

def test (v : Person) (n a h : Prop) := v=«rabbi-yehoshua-b-hananyah» ∧ (h ∨ (n ∧ a))

theorem criterion (n h : Prop) :
    test «rabbi-yehoshua-b-hananyah» n True h ∧ ¬test «rabbi-yehoshua-b-hananyah» n False h ↔ n ∧ ¬h := by
  simp [test] at * <;> grind

theorem boundary (n a : Prop) :
    test «rabbi-yehoshua-b-hananyah» n a True ∧ ¬test «rabbi-yehoshua-b-hananyah» n a False ↔ ¬n ∨ ¬a := by
  simp [test] at * <;> grind

end Talmud.TravelerLodgingLimits
