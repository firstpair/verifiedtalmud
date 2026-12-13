import VerifiedTalmud.Catalog

namespace Talmud.TwoStarHalves
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 1:1:8.
MODELING: Use Yose bar Abun’s argument with consistent classification of both two-star observations. Sizes are measured in common units. -/

def liable (p : Person) (early : Nat) (morning : Nat) (late : Nat) (required : Nat) (night : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ ((night ∧ early+morning≥required) ∨ (¬night ∧ late+morning≥required))

theorem robustThreshold (early : Nat) (morning : Nat) (late : Nat) (required : Nat) : liable «rebbi-yose-b-rebbu-abun» early morning late required True ∧ liable «rebbi-yose-b-rebbu-abun» early morning late required False ↔ min early late+morning≥required := by
  unfold liable at *
  grind

theorem threeHalves (early : Nat) (morning : Nat) (late : Nat) (required : Nat) (night : Prop) : 2*early=required → 2*morning=required → 2*late=required → liable «rebbi-yose-b-rebbu-abun» early morning late required night := by
  unfold liable at *
  grind

end Talmud.TwoStarHalves
