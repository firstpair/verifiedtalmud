import VerifiedTalmud.Catalog

namespace Talmud.ThreeMeals
open Catalog

/- SOURCE: Sukkah 39b:2–4.
MODELING: Sheshet limits the apparent unlimited purchase of the listed plants by the three-meal rule. Use a positive meal value in equal currency units, assuming ownerless produce. -/

def withinLimit (p : Person) (price : Nat) (meal : Nat) := p=«rav-sheshet» ∧ (price≤3*meal)

theorem criterion (price : Nat) (meal : Nat) (h : withinLimit «rav-sheshet» price meal) (extra : Nat) : withinLimit «rav-sheshet» (price+extra) meal ↔ extra≤3*meal-price := by
  unfold withinLimit at *
  grind

theorem consequence (price : Nat) (meal : Nat) : withinLimit «rav-sheshet» price meal ∧ ¬withinLimit «rav-sheshet» (price+1) meal ↔ price=3*meal := by
  unfold withinLimit at *
  grind

end Talmud.ThreeMeals
