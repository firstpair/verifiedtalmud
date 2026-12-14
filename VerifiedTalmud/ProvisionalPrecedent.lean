import VerifiedTalmud.Catalog

namespace Talmud.ProvisionalPrecedent
open Catalog

/- SOURCE: Sanhedrin 78b:5–7.
MODELING: Isolate Nehemiah’s appeal to a precedent where the basic classification was uncertain. Compare the Rabbis’ temporary-edict objection, holding other requirements fixed. -/

def broad (p : Person) (unknown : Prop) (usable : Prop) := p=«rabbi-nehemiyah» ∧ (usable ↔ unknown)

def restricted (unknown : Prop) (temporary : Prop) (usable : Prop) := usable ↔ unknown ∧ ¬temporary

theorem reasonToDistinguish (unknown : Prop) (temporary : Prop) (usable : Prop) : ¬(broad «rabbi-nehemiyah» unknown usable ↔ restricted unknown temporary usable) ↔ temporary ∧ unknown := by
  unfold broad restricted at *
  grind

theorem limitsOfComparison (unknown : Prop) (temporary : Prop) (usable : Prop) : ¬unknown → (broad «rabbi-nehemiyah» unknown usable ∧ restricted unknown temporary usable ↔ ¬usable) := by
  unfold broad restricted at *
  grind

end Talmud.ProvisionalPrecedent
