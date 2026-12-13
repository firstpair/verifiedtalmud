import VerifiedTalmud.Catalog

namespace Talmud.OathReleaseReading
open Catalog

/- SOURCE: Sotah 13a:16.
MODELING: Use Moses’ stated alternative and the narrated response. For the test assume successful removal implies prior revelation. Do not assert the converse of the release condition. -/

def alternative (p : Person) (revealed : Prop) (clear : Prop) := p=«moses» ∧ (¬revealed → clear)

def sequence (revealed : Prop) (carried : Prop) := carried → revealed

theorem continuingObligation (revealed : Prop) (clear : Prop) : alternative «moses» revealed clear → ¬clear → revealed := by
  unfold alternative at *
  grind

theorem effectOfDiscovery (revealed : Prop) (carried : Prop) : sequence revealed carried → carried → alternative «moses» revealed True ∧ alternative «moses» revealed False := by
  unfold alternative sequence at *
  grind

end Talmud.OathReleaseReading
