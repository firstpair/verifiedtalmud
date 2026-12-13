import VerifiedTalmud.Catalog

namespace Talmud.MixtureClasses
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 6:4:3.
MODELING: For Joshua's two mixture classes use a positive fixed measure for same-kind items with no route to permission. The original distinguishes that measure from the flavor test for mixed kinds. Vow classification is left open. -/

def releasable (p : Person) (amount : Nat) (same : Prop) (taste : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ ((same ∧ amount>0) ∨ (¬same ∧ taste))

def fixed (amount : Nat) (threshold : Nat) (same : Prop) (taste : Prop) := (same ∧ amount≥threshold) ∨ (¬same ∧ taste)

theorem criticalQuantities (amount : Nat) (threshold : Nat) (same : Prop) (taste : Prop) : threshold>0 → (¬(releasable «rabbi-yehoshua-b-hananyah» amount same taste ↔ fixed amount threshold same taste) ↔ same ∧ 0<amount ∧ amount<threshold) := by
  unfold releasable fixed at *
  grind

theorem whyFlavorCannotDecide (amount : Nat) (threshold : Nat) (same : Prop) (taste : Prop) : ¬same → ((releasable «rabbi-yehoshua-b-hananyah» amount same taste ∧ fixed amount threshold same taste) ↔ taste) := by
  unfold releasable fixed at *
  grind

end Talmud.MixtureClasses
