import VerifiedTalmud.Catalog

namespace Talmud.BuildingLayers
open Catalog

/- SOURCE: Shabbat 102b:5.
MODELING: Compare the three completion tests used to localize Yose's placement case. Preparation abbreviates alignment and earth. Middle requires mortar in addition. -/

def top (p : Person) (placed : Prop) := p=«rabbi-yose-b-chalafta» ∧ placed

def bottom (prepared : Prop) (placed : Prop) := placed ∧ prepared

def middle (prepared : Prop) (mortar : Prop) (placed : Prop) := placed ∧ prepared ∧ mortar

theorem onlyPlacement (prepared : Prop) (mortar : Prop) (placed : Prop) : top «rabbi-yose-b-chalafta» placed ∧ ¬bottom prepared placed ∧ ¬middle prepared mortar placed ↔ placed ∧ ¬prepared := by
  unfold top bottom middle at *
  grind

theorem exactlyTwoLevels (prepared : Prop) (mortar : Prop) (placed : Prop) : top «rabbi-yose-b-chalafta» placed ∧ bottom prepared placed ∧ ¬middle prepared mortar placed ↔ placed ∧ prepared ∧ ¬mortar := by
  unfold top bottom middle at *
  grind

end Talmud.BuildingLayers
