import VerifiedTalmud.Catalog

namespace Talmud.AppearanceRepair
open Catalog

/- SOURCE: Beitzah 18a:14.
MODELING: Rava distinguishes apparent repair from ordinary cooling. Isolate that rationale without inferring permission on other grounds. -/

def appearanceRepair (p : Person) (repair : Prop) (cooling : Prop) := p=rava ∧ (repair ∧ ¬cooling)

theorem criterion (repair : Prop) : appearanceRepair rava repair False ∧ ¬appearanceRepair rava repair True ↔ repair := by
  unfold appearanceRepair at *
  grind

theorem consequence (repair : Prop) (cooling : Prop) (other : Prop) : appearanceRepair rava (repair ∨ other) cooling ↔ appearanceRepair rava repair cooling ∨ appearanceRepair rava other cooling := by
  unfold appearanceRepair at *
  grind

end Talmud.AppearanceRepair
