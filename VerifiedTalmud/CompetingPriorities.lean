import VerifiedTalmud.Catalog

namespace Talmud.CompetingPriorities
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 3:1:5.
MODELING: The two general preference maxims can compete in a binary case. Test why a specific direction from Yohanan would matter. Treat applicability as hypothetical. -/

def priority (p : Person) (rabbiApplies : Prop) (chooseRabbi : Prop) := p=rabi ∧ (rabbiApplies → chooseRabbi)

def competing (p : Person) (yoseApplies : Prop) (chooseRabbi : Prop) := p=«rabbi-yose-b-chalafta» ∧ (yoseApplies → ¬chooseRabbi)

theorem noJointApplication (rabbiApplies : Prop) (yoseApplies : Prop) (chooseRabbi : Prop) : priority rabi rabbiApplies chooseRabbi → competing «rabbi-yose-b-chalafta» yoseApplies chooseRabbi → ¬(rabbiApplies ∧ yoseApplies) := by
  unfold priority competing at *
  grind

theorem specificResolution (yoseApplies : Prop) (chooseRabbi : Prop) : chooseRabbi → (competing «rabbi-yose-b-chalafta» yoseApplies chooseRabbi ↔ ¬yoseApplies) := by
  unfold competing at *
  grind

end Talmud.CompetingPriorities
