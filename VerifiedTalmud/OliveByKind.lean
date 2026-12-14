import VerifiedTalmud.Catalog

namespace Talmud.OliveByKind
open Catalog

/- SOURCE: Nazir 38b:1–3.
MODELING: Apply Akiva’s common threshold to two separately listed kinds under the baraita’s distinct-name reasoning. Isolate the two individual counts from any aggregate rule. -/

def both (p : Person) (first : Nat) (second : Nat) (olive : Nat) := p=Person.akiva ∧ olive≤first ∧ olive≤second

theorem lowerBound (first : Nat) (second : Nat) (olive : Nat) : both Person.akiva first second olive → 2*olive≤first+second := by
  unfold both at *
  grind

theorem exactDivision (first : Nat) (second : Nat) (olive : Nat) : first+second=2*olive → (both Person.akiva first second olive ↔ first=olive ∧ second=olive) := by
  unfold both at *
  grind

end Talmud.OliveByKind
