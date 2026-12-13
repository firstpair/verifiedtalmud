import VerifiedTalmud.Catalog

namespace Talmud.SufficientForBoth
open Catalog

/- SOURCE: Zevachim 75a:3.
MODELING: Read Rabbi's test for one combined allocation as requiring enough for both components in common units. Compare with testing each minimum against the entire quantity separately. -/

def joint (p : Person) (total : Nat) (leftNeed : Nat) (rightNeed : Nat) := p=rabi ∧ total≥leftNeed+rightNeed

def separateTest (total : Nat) (leftNeed : Nat) (rightNeed : Nat) := total≥leftNeed ∧ total≥rightNeed

theorem whyTwoMinimaMatter (total : Nat) (leftNeed : Nat) (rightNeed : Nat) : separateTest total leftNeed rightNeed → ¬joint rabi total leftNeed rightNeed → leftNeed>0 ∧ rightNeed>0 ∧ total-leftNeed<rightNeed := by
  unfold joint separateTest at *
  grind

theorem feasibleDivision (total : Nat) (leftNeed : Nat) (rightNeed : Nat) : joint rabi total leftNeed rightNeed ↔ ∃ a b : Nat, a+b=total ∧ leftNeed≤a ∧ rightNeed≤b := by
  unfold joint
  constructor
  · intro h
    exact ⟨leftNeed,total-leftNeed,by omega,by omega,by omega⟩
  · rintro ⟨a,b,h,h₁,h₂⟩
    exact ⟨rfl, by omega⟩

end Talmud.SufficientForBoth
