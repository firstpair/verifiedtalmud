import VerifiedTalmud.Catalog

namespace Talmud.NonmonotoneCategories
open Catalog

/- SOURCE: Chullin 76a:10–11.
MODELING: Isolate Ashi’s answer as a challenge to monotonic transfer between two distinct categories. The variables encode textual classifications only. -/

def transfer (lowDisqualified : Prop) (highDisqualified : Prop) := lowDisqualified → highDisqualified

def answer (p : Person) (lowDisqualified : Prop) (highDisqualified : Prop) := p=«rav-ashi» ∧ ¬(lowDisqualified ↔ highDisqualified)

theorem exactObstacle (lowDisqualified : Prop) (highDisqualified : Prop) : answer «rav-ashi» lowDisqualified highDisqualified → (¬transfer lowDisqualified highDisqualified ↔ lowDisqualified) := by
  unfold transfer answer at *
  grind

theorem symmetryOfTheObjection (lowDisqualified : Prop) (highDisqualified : Prop) : answer «rav-ashi» lowDisqualified highDisqualified → (transfer lowDisqualified highDisqualified ↔ ¬(highDisqualified → lowDisqualified)) := by
  unfold transfer answer at *
  grind

end Talmud.NonmonotoneCategories
