import VerifiedTalmud.Catalog

namespace Talmud.ValuationPriority
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 6:1:10.
MODELING: Distinguish purchase price and valuation. Model Jeremiah’s proposed priority lexicographically, testing it only on conflicting rankings. -/

def choose (p : Person) (bodyA : Nat) (bodyB : Nat) (looksA : Nat) (looksB : Nat) := p=«rabbi-yirmeyah» ∧ (bodyB<bodyA ∨ bodyB=bodyA ∧ looksB<looksA)

def matchValue (valueA : Nat) (valueB : Nat) := valueA=valueB

theorem wrongProxy (priceA : Nat) (priceB : Nat) (valueA : Nat) (valueB : Nat) : ((priceA=priceB ∨ valueA=valueB) ∧ ¬(priceA=priceB ∧ valueA=valueB)) → (matchValue valueA valueB ↔ priceA≠priceB) := by
  unfold matchValue at *
  grind

theorem conflictingRankings (bodyA : Nat) (bodyB : Nat) (looksA : Nat) (looksB : Nat) : bodyB<bodyA → looksA<looksB → choose «rabbi-yirmeyah» bodyA bodyB looksA looksB ∧ ¬choose «rabbi-yirmeyah» bodyB bodyA looksB looksA := by
  unfold choose at *
  grind

end Talmud.ValuationPriority
