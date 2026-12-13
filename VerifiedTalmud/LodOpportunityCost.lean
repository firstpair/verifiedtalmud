import VerifiedTalmud.Catalog

namespace Talmud.LodOpportunityCost
open Catalog

/- SOURCE: Jerusalem Talmud Peah 8:8:14.
MODELING: Test Hama's reported expenditure against Hoshaiah's suggested alternative in a fixed budget model. Cost denotes a positive amount to support one student. -/

def allocation (p : Person) (budget : Nat) (building : Nat) (study : Nat) (cost : Nat) := p=«rabbi-chami-b-chaninah» ∧ budget=building+study ∧ 0<cost

theorem tradeoff (budget : Nat) (building : Nat) (study : Nat) (cost : Nat) : allocation «rabbi-chami-b-chaninah» budget building study cost → ∀ b : Nat, budget=b+(study+cost) → b+cost=building := by
  unfold allocation at *
  grind

theorem affordability (budget : Nat) (building : Nat) (study : Nat) (cost : Nat) : allocation «rabbi-chami-b-chaninah» budget building study cost → ((∃ b : Nat, budget=b+(study+cost)) ↔ cost≤building) := by
  unfold allocation
  intro h
  constructor
  · grind
  · intro g; exact ⟨building-cost, by grind⟩

end Talmud.LodOpportunityCost
