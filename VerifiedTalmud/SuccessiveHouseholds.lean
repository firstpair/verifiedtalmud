import VerifiedTalmud.Catalog

namespace Talmud.SuccessiveHouseholds
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 9:6:1.
MODELING: Follow the successive households in the listed order with surviving sons. Model access through the earlier priestly or Levitical household subject to later marriage. -/

def successiveHouseholds (priest : Prop) (levite : Prop) (israel : Prop) (teruma : Prop) (tithe : Prop) := (teruma ↔ priest ∧ ¬levite ∧ ¬israel) ∧ (tithe ↔ levite ∧ ¬israel)

theorem criterion (priest : Prop) (levite : Prop) (israel : Prop) (teruma : Prop) (tithe : Prop) (h : successiveHouseholds priest levite israel teruma tithe) : ¬(teruma ∧ tithe) := by
  unfold successiveHouseholds at *
  grind

theorem consequence (israel : Prop) : successiveHouseholds True True israel False False ↔ israel := by
  unfold successiveHouseholds at *
  grind

end Talmud.SuccessiveHouseholds
