import VerifiedTalmud.Catalog

namespace Talmud.ValuationFloor
open Catalog

/- SOURCE: Arakhin 4a:7–12.
MODELING: Distinguish the proposed link to the half-shekel obligation in Rava's explanation from Abaye's minimum valuation reading. Use integral payment units per sela. Coverage of priests is maintained even in ben Bukhri's exemption scenario. -/

def proposed (p : Person) (obligated : Prop) (covered : Prop) := p=rava ∧ (covered ↔ obligated)

def floorRule (p : Person) (payment : Nat) (sela : Nat) (covered : Prop) := p=abaye ∧ (covered → sela≤payment)

theorem differentReadings (payment : Nat) (sela : Nat) (obligated : Prop) (covered : Prop) : ¬obligated → covered → (¬proposed rava obligated covered ∧ floorRule abaye payment sela covered ↔ sela≤payment) := by
  unfold proposed floorRule at *
  grind

theorem exemptionCannotWaiveMinimum (payment : Nat) (sela : Nat) (obligated : Prop) (covered : Prop) : payment<sela → ¬obligated → ((proposed rava obligated covered ∧ floorRule abaye payment sela covered ↔ ¬covered) ∧ (floorRule abaye payment sela covered → ¬covered)) := by
  unfold proposed floorRule at *
  grind

end Talmud.ValuationFloor
