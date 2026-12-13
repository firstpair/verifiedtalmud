import VerifiedTalmud.Catalog

namespace Talmud.BareDelivery
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 1:5:3.
MODELING: Compare Zeira’s construction of Rabbi’s rule with the sages. Bare delivery means neither explicit instruction. Exclude contradictory explicit commands. -/

def first (p : Person) (release : Prop) (acquired : Prop) := p=rabi ∧ (acquired ↔ release)

def second (write : Prop) (acquired : Prop) := acquired ↔ ¬write

theorem ambiguity (release : Prop) (write : Prop) (acquired : Prop) : ¬(release ∧ write) → (¬(first rabi release acquired ↔ second write acquired) ↔ ¬release ∧ ¬write) := by
  unfold first second at *
  grind

theorem sharedSuccess (release : Prop) (write : Prop) (acquired : Prop) : first rabi release acquired ∧ second write acquired ∧ acquired ↔ acquired ∧ release ∧ ¬write := by
  unfold first second at *
  grind

end Talmud.BareDelivery
