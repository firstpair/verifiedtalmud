import VerifiedTalmud.Catalog

namespace Talmud.ContextualDerivation
open Catalog

/- SOURCE: Keritot 4b:9–10.
MODELING: Compare the two context rules for deriving the scope of a prohibition. Inputs represent available contextual evidence of either kind, not penalties imposed. -/

def judah (p : Person) (prohibition : Prop) (karet : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (prohibition ∨ karet)

def others (prohibition : Prop) := prohibition

theorem pointOfDivergence (prohibition : Prop) (karet : Prop) : ¬(judah «rabbi-yehudah-b-ilai» prohibition karet ↔ others prohibition) ↔ karet ∧ ¬prohibition := by
  unfold judah others at *
  grind

theorem lossOfEvidence (prohibition : Prop) (karet : Prop) : prohibition → (¬judah «rabbi-yehudah-b-ilai» False karet ∧ ¬others False ↔ ¬karet) := by
  unfold judah others at *
  grind

end Talmud.ContextualDerivation
