import VerifiedTalmud.Catalog

namespace Talmud.WatchScheduleReversal
open Catalog

/- SOURCE: Taanit 26a:9–10.
MODELING: Compare Rabbi Akiva's first schedule with the revision on Ben Azzai's report of Rabbi Yehoshua. Afternoon and closing indicate omission of the watch. Hold morning separate. -/

def first (p : Person) (additional : Prop) (wood : Prop) (afternoon : Prop) (closing : Prop) := p=Person.akiva ∧ (afternoon ↔ wood) ∧ (closing ↔ additional)

def later (p : Person) (additional : Prop) (wood : Prop) (afternoon : Prop) (closing : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (afternoon ↔ additional) ∧ (closing ↔ wood)

theorem sharedPrediction (additional : Prop) (wood : Prop) (afternoon : Prop) (closing : Prop) : first Person.akiva additional wood afternoon closing ∨ later «rabbi-yehoshua-b-hananyah» additional wood afternoon closing → (first Person.akiva additional wood afternoon closing ∧ later «rabbi-yehoshua-b-hananyah» additional wood afternoon closing ↔ (additional ↔ wood)) := by
  unfold first later at *
  grind

theorem isolatingTheRevision (additional : Prop) (wood : Prop) (afternoon : Prop) (closing : Prop) : additional → ¬wood → later «rabbi-yehoshua-b-hananyah» additional wood afternoon closing → afternoon ∧ ¬closing ∧ ¬first Person.akiva additional wood afternoon closing := by
  unfold first later at *
  grind

end Talmud.WatchScheduleReversal
