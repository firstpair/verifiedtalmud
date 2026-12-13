import VerifiedTalmud.Catalog

namespace Talmud.LivingAndDeadUses
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 8:3:9.
MODELING: Model the selection test reported in Rabbi Simai's name. Within the two proposed uses, burial goods fail the living-use premise and anointing satisfies the asymmetry. -/

def test (p : Person) (living : Prop) (dead : Prop) := p=«rebbi-simai» ∧ living ∧ ¬dead

def cases (living : Prop) (dead : Prop) (burial : Prop) (anoint : Prop) := (burial ∨ anoint) ∧ (burial → ¬living) ∧ (anoint → living ∧ ¬dead)

theorem eliminatingShrouds (living : Prop) (dead : Prop) (burial : Prop) (anoint : Prop) : cases living dead burial anoint → test «rebbi-simai» living dead → anoint ∧ ¬burial := by
  unfold test cases at *
  grind

theorem needForTheLivingCriterion (living : Prop) (dead : Prop) (burial : Prop) (anoint : Prop) : cases living dead burial anoint → ¬dead → (¬test «rebbi-simai» living dead ↔ burial) := by
  unfold test cases at *
  grind

end Talmud.LivingAndDeadUses
