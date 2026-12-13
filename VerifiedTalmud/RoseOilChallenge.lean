import VerifiedTalmud.Catalog

namespace Talmud.RoseOilChallenge
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 14:4:13.
MODELING: Read Rav’s rhetorical question as evidence of ordinary use by a poor recipient. Test the proposed exclusion on that evidence. -/

def observation (p : Person) (poor : Prop) (gift : Prop) (uses : Prop) := p=rav ∧ (poor ∧ gift → uses)

def exclusion (poor : Prop) (uses : Prop) (restricted : Prop) := poor ∧ restricted → ¬uses

theorem refutation (poor : Prop) (gift : Prop) (uses : Prop) (restricted : Prop) : observation rav poor gift uses → exclusion poor uses restricted → poor → gift → ¬restricted := by
  unfold observation exclusion at *
  grind

theorem logicalHinge (poor : Prop) (gift : Prop) (uses : Prop) (restricted : Prop) : poor → restricted → (observation rav poor gift uses ∧ exclusion poor uses restricted ↔ ¬gift ∧ ¬uses) := by
  unfold observation exclusion at *
  grind

end Talmud.RoseOilChallenge
