import VerifiedTalmud.Catalog

namespace Talmud.OrphansNotePreservation
open Catalog

/- SOURCE: Shevuot 48b:7–8.
MODELING: Pappa keeps an orphan's note outstanding while the adverse view remains possible and a favorable judgment could stand. Test each precaution separately. -/

def policy (p : Person) (adverse : Prop) (award : Prop) (collect : Prop) (destroy : Prop) := p=«rav-pappa» ∧ (adverse → ¬collect) ∧ (award → ¬destroy)

theorem preserveWithoutCollecting (adverse : Prop) (award : Prop) (collect : Prop) (destroy : Prop) : adverse → award → (policy «rav-pappa» adverse award collect destroy ↔ ¬collect ∧ ¬destroy) := by
  unfold policy at *
  grind

theorem whichUncertaintyMatters (adverse : Prop) (award : Prop) : policy «rav-pappa» adverse award True False ↔ ¬adverse := by
  unfold policy at *
  grind

end Talmud.OrphansNotePreservation
