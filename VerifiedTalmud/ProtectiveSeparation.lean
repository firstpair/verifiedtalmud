import VerifiedTalmud.Catalog

namespace Talmud.ProtectiveSeparation
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 3:12:4.
MODELING: Take the reply to distinguish the special child-protection case. Compare only freedom from the stated three months condition, not broader marital eligibility. -/

def free (p : Person) (months : Nat) (special : Prop) (possible : Prop) := p=«rabbi-yirmeyah» ∧ (¬special ∨ ¬possible ∨ 3≤months)

theorem immediateReturn (special : Prop) (possible : Prop) : free «rabbi-yirmeyah» 0 special possible ↔ ¬(special ∧ possible) := by
  unfold free at *
  grind

theorem earliestMonth (months : Nat) (special : Prop) (possible : Prop) : ¬(free «rabbi-yirmeyah» months special possible ↔ free «rabbi-yirmeyah» (months+1) special possible) ↔ months=2 ∧ special ∧ possible := by
  unfold free at *
  grind

end Talmud.ProtectiveSeparation
