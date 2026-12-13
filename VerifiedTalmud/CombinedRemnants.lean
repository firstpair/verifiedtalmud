import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 26a:6-7. Rabbi Yehoshua distinguishes separate meat or fat thresholds from the wholly burned offering where they combine.
MODEL: Measure both in nonnegative subdivisions of one olive. Exclude the meal offering.
-/
namespace Talmud.CombinedRemnants
open Catalog

def test (v : Person) (whole : Prop) (unit meat fat : Nat) := v=«rabbi-yehoshua-b-hananyah» ∧ (unit≤meat ∨ unit≤fat ∨ (whole ∧ unit≤meat+fat))

theorem gap (u m f : Nat) :
    (test «rabbi-yehoshua-b-hananyah» True u m f ∧ ¬test «rabbi-yehoshua-b-hananyah» False u m f) ↔ max m f<u ∧ u≤m+f := by
  simp [test] at * <;> omega

theorem equal (u m : Nat) :
    (test «rabbi-yehoshua-b-hananyah» True u m m ∧ ¬test «rabbi-yehoshua-b-hananyah» False u m m) ↔ m<u ∧ u≤2*m := by
  simp [test] at * <;> omega

end Talmud.CombinedRemnants
