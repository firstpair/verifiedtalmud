import VerifiedTalmud.Catalog

namespace Talmud.CombinedOliveMeasure
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 2:1:14.
MODELING: Use only the positive report of Rabbi Meir's olive measure at the end. The opening Hebrew has a negative absent from the English. Do not infer the opening attribution. -/

def combined (p : Person) (firstPart : Nat) (secondPart : Nat) (olive : Nat) := p=«rabbi-meir» ∧ olive≤firstPart+secondPart

def separate (firstPart : Nat) (secondPart : Nat) (olive : Nat) := olive≤firstPart ∨ olive≤secondPart

theorem jointThreshold (firstPart : Nat) (secondPart : Nat) (olive : Nat) : firstPart<olive → (combined «rabbi-meir» firstPart secondPart olive ∧ ¬separate firstPart secondPart olive ↔ olive-firstPart≤secondPart ∧ secondPart<olive) := by
  unfold combined separate at *
  grind

theorem necessaryContributors (firstPart : Nat) (secondPart : Nat) (olive : Nat) : combined «rabbi-meir» firstPart secondPart olive → ¬separate firstPart secondPart olive → 0<firstPart ∧ 0<secondPart ∧ firstPart+secondPart<2*olive := by
  unfold combined separate at *
  grind

end Talmud.CombinedOliveMeasure
