import VerifiedTalmud.Catalog

namespace Talmud.PrayerAndBreakfast
open Catalog

/- SOURCE: Berakhot 10b:29–30.
MODELING: Compare the eating-before-prayer reading reported by Rabbi Yose son of Rabbi Hanina with the combined description of eating and drinking before prayer. No permission follows from a missing element. -/

def eats (p : Person) (meal : Nat) (prayer : Nat) := p=«rabbi-yose-b-chanina» ∧ meal<prayer

def both (meal : Nat) (drink : Nat) (prayer : Nat) := meal<prayer ∧ drink<prayer

theorem narrativeScope (meal : Nat) (drink : Nat) (prayer : Nat) : ¬(eats «rabbi-yose-b-chanina» meal prayer ↔ both meal drink prayer) ↔ meal<prayer ∧ prayer≤drink := by
  unfold eats both at *
  grind

theorem priorDrink (meal : Nat) (drink : Nat) (prayer : Nat) : drink≤meal → (eats «rabbi-yose-b-chanina» meal prayer ↔ both meal drink prayer) := by
  unfold eats both at *
  grind

end Talmud.PrayerAndBreakfast
