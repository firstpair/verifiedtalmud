import VerifiedTalmud.Catalog

namespace Talmud.ChairSteps
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 3:8:3.
MODELING: Compare Ila's application to impurity with an unrestricted extension to the other two named contexts. Treat the three-step boundary as inclusive. No harmonization of attributions. -/

def limited (p : Person) (steps : Nat) (impurity : Prop) := p=«rabbi-ila-jerusalem» ∧ steps≤3 ∧ impurity

def wide (steps : Nat) := steps≤3

theorem scopeDifference (steps : Nat) (impurity : Prop) : wide steps ∧ ¬limited «rabbi-ila-jerusalem» steps impurity ↔ steps≤3 ∧ ¬impurity := by
  unfold limited wide at *
  grind

theorem fourthStep (steps : Nat) (impurity : Prop) : limited «rabbi-ila-jerusalem» steps impurity ∧ ¬limited «rabbi-ila-jerusalem» (steps+1) impurity ↔ steps=3 ∧ impurity := by
  unfold limited at *
  grind

end Talmud.ChairSteps
