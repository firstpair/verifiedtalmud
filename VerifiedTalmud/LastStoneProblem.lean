import VerifiedTalmud.Catalog

namespace Talmud.LastStoneProblem
open Catalog

/- SOURCE: Avodah Zarah 51a:8–9.
MODELING: Test the final-stone objection in an ordered sequence. Under Rav Ashi's answer self-reference adds the current stone to the possible later witnesses. -/

def later (position : Nat) (total : Nat) := 0<position ∧ position<total

def selfAlso (p : Person) (position : Nat) (total : Nat) := p=«rav-ashi» ∧ 0<position ∧ position≤total

theorem boundaryCase (position : Nat) (total : Nat) : selfAlso «rav-ashi» position total ∧ ¬later position total ↔ position=total ∧ 0<total := by
  unfold later selfAlso at *
  grind

theorem successorEffect (position : Nat) (total : Nat) : later position (total+1) ↔ selfAlso «rav-ashi» position total := by
  unfold later selfAlso at *
  grind

end Talmud.LastStoneProblem
