import VerifiedTalmud.Catalog

namespace Talmud.ProduceDerivatives
open Catalog

/- SOURCE: Nedarim 57a:1–2.
MODELING: Compare growths under the object formula with those under the eating formula. Keep seed persistence separate from generation number and restrict to the first two generations. -/

def produceDerivatives (generation : Nat) (objectVow : Prop) (persists : Prop) := 1≤generation ∧ generation≤2 ∧ (objectVow ∨ persists)

theorem criterion (generation : Nat) (persists : Prop) : produceDerivatives generation True persists ∧ ¬produceDerivatives generation False persists ↔ (generation=1 ∨ generation=2) ∧ ¬persists := by
  unfold produceDerivatives at *
  grind

theorem consequence (persists : Prop) : produceDerivatives 2 False persists ↔ persists := by
  unfold produceDerivatives at *
  grind

end Talmud.ProduceDerivatives
