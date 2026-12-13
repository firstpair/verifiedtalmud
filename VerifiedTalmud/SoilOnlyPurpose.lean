import VerifiedTalmud.Catalog

namespace Talmud.SoilOnlyPurpose
open Catalog

/- SOURCE: Chagigah 10a:14–16.
MODELING: Test two independent grounds for the exemption in the soil example. Yehuda's alternative explanation invokes destructive effect and Shimon's invokes the unneeded primary result. -/

def purpose (p : Person) (needsPit : Prop) := p=«shimon-bar-yochai» ∧ ¬needsPit

def damage (p : Person) (damages : Prop) := p=«rabbi-yehudah-b-ilai» ∧ damages

theorem whyTheRulingCannotDecide (needsPit : Prop) (damages : Prop) : purpose «shimon-bar-yochai» needsPit ∧ damage «rabbi-yehudah-b-ilai» damages ↔ ¬needsPit ∧ damages := by
  unfold purpose damage at *
  grind

theorem constructiveWitness (needsPit : Prop) (damages : Prop) : purpose «shimon-bar-yochai» needsPit ∧ ¬damage «rabbi-yehudah-b-ilai» damages ↔ ¬needsPit ∧ ¬damages := by
  unfold purpose damage at *
  grind

end Talmud.SoilOnlyPurpose
