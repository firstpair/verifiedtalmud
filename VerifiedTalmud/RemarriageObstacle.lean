import VerifiedTalmud.Catalog

namespace Talmud.RemarriageObstacle
open Catalog

/- SOURCE: Arakhin 23a:12.
MODELING: Test the proposal in Abaye's exchange with Rava. Model court appearance as triggering the vow and priestly status as an independent bar. Treat absence of either obstacle only as passing these screens. -/

def procedure (p : Person) (court : Prop) (vow : Prop) := p=rava ∧ (court → vow)

def screen (vow : Prop) (priest : Prop) (possible : Prop) := possible ↔ ¬vow ∧ ¬priest

theorem whatSuccessRequires (court : Prop) (vow : Prop) (priest : Prop) (possible : Prop) : procedure rava court vow → screen vow priest possible → possible → ¬court ∧ ¬priest := by
  unfold procedure screen at *
  grind

theorem whyBypassFails (court : Prop) (vow : Prop) (priest : Prop) (possible : Prop) : procedure rava court vow → screen vow priest possible → ¬vow → ¬court ∧ (¬possible ↔ priest) := by
  unfold procedure screen at *
  grind

end Talmud.RemarriageObstacle
