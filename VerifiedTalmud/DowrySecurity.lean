import VerifiedTalmud.Catalog

namespace Talmud.DowrySecurity
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 5:3:6.
MODELING: Compare Zeira’s report of Ila collecting with Yasa’s contingent undertaking. Distinguish taking funds from assuming personal responsibility on challenge. -/

def payment (p : Person) (collect : Prop) (estate : Prop) := p=«rabbi-ila-jerusalem» ∧ collect ∧ estate

def personal (estate : Prop) (contested : Prop) (undertaken : Prop) := estate ∧ contested ∧ undertaken

theorem contingency (collect : Prop) (estate : Prop) (contested : Prop) (undertaken : Prop) : payment «rabbi-ila-jerusalem» collect estate → (personal estate contested undertaken ↔ contested ∧ undertaken) := by
  unfold payment personal at *
  grind

theorem independentDecision  : payment «rabbi-ila-jerusalem» True True ∧ ¬personal True False True := by
  unfold payment personal at *
  grind

end Talmud.DowrySecurity
