import VerifiedTalmud.Catalog

namespace Talmud.OgDoorSelection
open Catalog

/- SOURCE: Eruvin 30a:5–6.
MODELING: Compare Johanan's four-handbreadth opening with the explanation that the unique large opening will be widened for Og. Take every other width below four and actual passage to require more than four. -/

def door (p : Person) (ordinary : Nat) (chosen : Nat) := p=«rabbi-yochanan-b-napacha» ∧ ordinary<4 ∧ chosen=4

def passage (p : Person) (chosen : Nat) (required : Nat) := p=«og» ∧ chosen<required

theorem wideningEconomy (ordinary : Nat) (chosen : Nat) (required : Nat) : door «rabbi-yochanan-b-napacha» ordinary chosen → passage «og» chosen required → required-chosen<required-ordinary := by
  unfold door passage at *
  grind

theorem noFixedFit (ordinary : Nat) (chosen : Nat) (required : Nat) : door «rabbi-yochanan-b-napacha» ordinary chosen → passage «og» chosen required → ∀ n, (4≤chosen+n ∧ chosen+n<required) ↔ n<required-4 := by
  unfold door passage at *
  grind

end Talmud.OgDoorSelection
