import VerifiedTalmud.Catalog

namespace Talmud.ThreeHarvestReserve
open Catalog

/- SOURCE: Bava Batra 90b:9.
MODELING: Model Yose son of Hanina’s instruction as a reserve covering three successive needs without replenishment. Do not infer an exception during drought. -/

def enough (p : Person) (stock : Nat) (prior : Nat) (sabbath : Nat) (next : Nat) := p=«rabbi-yose-b-chanina» ∧ prior+sabbath+next≤stock

theorem lastYear (stock : Nat) (prior : Nat) (sabbath : Nat) (next : Nat) : prior+sabbath≤stock → (enough «rabbi-yose-b-chanina» stock prior sabbath next ↔ next≤stock-prior-sabbath) := by
  unfold enough at *
  grind

theorem tightSupply (stock : Nat) (prior : Nat) (sabbath : Nat) (next : Nat) : enough «rabbi-yose-b-chanina» stock prior sabbath next → stock<prior+sabbath+next+1 → stock-prior=sabbath+next := by
  unfold enough at *
  grind

end Talmud.ThreeHarvestReserve
