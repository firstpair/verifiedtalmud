import VerifiedTalmud.Catalog

namespace Talmud.WritingMediaDistinction
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 2:3:8.
MODELING: Compare only the features of a scroll transferred in the two analogies. Treat detachment as a separate test and avoid deciding the later question about food handles. -/

def specific (p : Person) (living : Prop) (food : Prop) := p=«rabbi-yose-hagelili» ∧ ¬living ∧ ¬food

def rabbis (detached : Prop) := detached

theorem foodCountercase (living : Prop) (food : Prop) (detached : Prop) : detached → ¬living → (rabbis detached ∧ ¬specific «rabbi-yose-hagelili» living food ↔ food) := by
  unfold specific rabbis at *
  grind

theorem reversedObstacle (living : Prop) (food : Prop) (detached : Prop) : specific «rabbi-yose-hagelili» living food ∧ ¬rabbis detached ↔ ¬detached ∧ ¬living ∧ ¬food := by
  unfold specific rabbis at *
  grind

end Talmud.WritingMediaDistinction
