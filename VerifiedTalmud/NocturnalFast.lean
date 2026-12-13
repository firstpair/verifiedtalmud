import VerifiedTalmud.Catalog

namespace Talmud.NocturnalFast
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 3:11:2.
MODELING: Separate the sunrise criterion from Yudan’s precaution while the community may decide to complete the fast. Equality left out. -/

def clearToDrink (p : Person) (rain : Nat) (dawn : Nat) (reconsider : Prop) := p=«rabbi-yudan» ∧ rain<dawn ∧ ¬reconsider

theorem residualDoubt (rain : Nat) (dawn : Nat) (reconsider : Prop) : rain<dawn → (¬clearToDrink «rabbi-yudan» rain dawn reconsider ↔ reconsider) := by
  unfold clearToDrink at *
  grind

theorem cutoffSensitivity (rain : Nat) (dawn : Nat) (delay : Nat) (reconsider : Prop) : clearToDrink «rabbi-yudan» rain dawn reconsider → (¬clearToDrink «rabbi-yudan» (rain+delay) dawn reconsider ↔ dawn-rain≤delay) := by
  unfold clearToDrink at *
  grind

end Talmud.NocturnalFast
