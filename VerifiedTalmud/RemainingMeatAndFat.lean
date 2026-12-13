import VerifiedTalmud.Catalog
/-! 109a:14-109b:2. Rabbi Yehoshua’s two tests in units of half an olive-bulk. This models animal offerings alone. -/
namespace Talmud.RemainingMeatAndFat
open Catalog

def permits (p : Person) (burnt : Bool) (meat fat : Nat) : Prop :=
  p = «rabbi-yehoshua-b-hananyah» ∧ (if burnt then 2 ≤ meat + fat else 2 ≤ meat ∨ 2 ≤ fat)

theorem combination (m f : Nat) :
    (permits «rabbi-yehoshua-b-hananyah» true m f ∧ ¬ permits «rabbi-yehoshua-b-hananyah» false m f) ↔ m = 1 ∧ f = 1 := by
  simp [permits]
  omega

theorem inclusion (m f : Nat) :
    permits «rabbi-yehoshua-b-hananyah» false m f → permits «rabbi-yehoshua-b-hananyah» true m f := by
  simp [permits]
  omega

end Talmud.RemainingMeatAndFat
