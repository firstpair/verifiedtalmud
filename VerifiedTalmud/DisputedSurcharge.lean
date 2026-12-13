import VerifiedTalmud.Catalog

namespace Talmud.DisputedSurcharge
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 7:2:4.
MODELING: Test the proposed limitation of Joshua's exemption to the surcharge against the full exemption reading. -/

def full (p : Person) (principal : Prop) (fifth : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ ¬principal ∧ ¬fifth

def limited (p : Person) (principal : Prop) (fifth : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ principal ∧ ¬fifth

theorem whatTheAccountsShare (principal : Prop) (fifth : Prop) : full «rabbi-yehoshua-b-hananyah» principal fifth ∨ limited «rabbi-yehoshua-b-hananyah» principal fifth ↔ ¬fifth := by
  unfold full limited at *
  grind

theorem againstEliezer (principal : Prop) (fifth : Prop) : principal → ¬full «rabbi-yehoshua-b-hananyah» principal fifth ∧ (¬limited «rabbi-yehoshua-b-hananyah» principal fifth ↔ fifth) := by
  unfold full limited at *
  grind

end Talmud.DisputedSurcharge
