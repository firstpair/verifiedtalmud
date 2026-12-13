import VerifiedTalmud.Catalog

namespace Talmud.BetrothalAccess
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 6:3:1.
MODELING: For the relationships listed, compare current betrothal with termination after betrothal or after full marriage. Termination includes widowhood and divorce. The ongoing full marriage case is outside this comparison. -/

def eligible (p : Option Person) (ended full : Prop) :=
  (ended ∧ ¬full) ∨
  (¬ended ∧ ¬full ∧ (p=some «rabbi-elazar-b-shamua» ∨ p=some «shimon-bar-yochai»))

theorem gap (e f : Prop) :
    (eligible (some «rabbi-elazar-b-shamua») e f ∧ ¬eligible none e f) ↔ ¬e ∧ ¬f := by
  unfold eligible
  grind

theorem outcome (e f : Prop) :
    (eligible (some «shimon-bar-yochai») e f ↔ eligible (some «shimon-bar-yochai») True f) ∧
    ((eligible none e f ↔ eligible none True f) ↔ e ∨ f) := by
  unfold eligible
  grind

end Talmud.BetrothalAccess
