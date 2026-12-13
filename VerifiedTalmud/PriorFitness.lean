import VerifiedTalmud.Catalog

namespace Talmud.PriorFitness
open Catalog

/- SOURCE: Meilah 2a:3.
MODELING: Yehoshua’s rule tests for any prior period of permission. Use a half-open interval from first eligibility to disqualification and assume no other eligibility interval. -/

def misuse (p : Person) (eligible : Nat) (blocked : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ (¬(eligible<blocked))

theorem criterion (eligible : Nat) (blocked : Nat) (h : eligible+1=blocked) : ¬misuse «rabbi-yehoshua-b-hananyah» eligible blocked := by
  unfold misuse at *
  grind

theorem consequence (eligible : Nat) (blocked : Nat) : misuse «rabbi-yehoshua-b-hananyah» eligible blocked ∧ ¬misuse «rabbi-yehoshua-b-hananyah» eligible (blocked+1) ↔ eligible=blocked := by
  unfold misuse at *
  grind

end Talmud.PriorFitness
