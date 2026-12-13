import VerifiedTalmud.Catalog

namespace Talmud.LaterRainfallTests
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 1:3:3.
MODELING: Treat late rain using independent positive thresholds for rinsing the tile surface and hypothetical lid soaking. Make no assumption which is larger or whether the minimum rule belongs to fasting. -/

def tile (p : Person) (amount : Nat) (brick : Nat) := p=«rabbi-yochanan-b-napacha» ∧ brick≤amount

def cover (p : Person) (amount : Nat) (lid : Nat) := p=«rabbi-shimon-b-lakish» ∧ lid≤amount

theorem whichTestIsStricter (amount : Nat) (brick : Nat) (lid : Nat) : tile «rabbi-yochanan-b-napacha» amount brick ∧ ¬cover «rabbi-shimon-b-lakish» amount lid ↔ brick≤amount ∧ amount<lid := by
  unfold tile cover at *
  grind

theorem agreementForAllAmounts (brick : Nat) (lid : Nat) : (∀ n : Nat, tile «rabbi-yochanan-b-napacha» n brick ↔ cover «rabbi-shimon-b-lakish» n lid) ↔ brick=lid := by
  unfold tile cover
  constructor
  · intro h
    have a := h brick
    have b := h lid
    grind
  · grind

end Talmud.LaterRainfallTests
