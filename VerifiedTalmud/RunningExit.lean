import VerifiedTalmud.Catalog

namespace Talmud.RunningExit
open Catalog

/- SOURCE: Shevuot 17a:7.
MODELING: Contrast Rabba’s longer-route answer with the time-only alternative in Abaye’s question. Consider travel without another ground of liability. -/

def separates (p : Person) (long : Prop) (elapsed : Nat) (normal : Nat) := p=«rabbah-b-nachmani» ∧ (long ∧ elapsed≤normal)

theorem criterion (long : Prop) (elapsed : Nat) (normal : Nat) (d : Nat) (h : d≤elapsed) : separates «rabbah-b-nachmani» long (elapsed-d) normal ↔ long ∧ elapsed-normal≤d := by
  unfold separates at *
  grind

theorem consequence (long : Prop) (elapsed : Nat) (normal : Nat) : separates «rabbah-b-nachmani» long elapsed normal ∧ ¬separates «rabbah-b-nachmani» long (elapsed+1) normal ↔ long ∧ elapsed=normal := by
  unfold separates at *
  grind

end Talmud.RunningExit
