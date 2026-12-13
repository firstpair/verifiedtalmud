import VerifiedTalmud.Catalog

namespace Talmud.RootAllocation
open Catalog

/- SOURCE: Gittin 22a:8–9.
MODELING: The two rival counterfactuals would each eliminate vegetation. To compare their reach, assume an intervening height and available amounts of earth each owner could remove or add in equal units. -/

def rootAllocation (p : Person) (height : Nat) (remove : Nat) (fill : Nat) :=
 (p=«rabbi-meir» ∧ (height≤remove)) ∨ (p=«rabbi-yehudah-b-ilai» ∧ (height≤fill))

theorem contrast (height : Nat) (remove : Nat) (fill : Nat) : rootAllocation «rabbi-meir» height remove fill ∧ rootAllocation «rabbi-yehudah-b-ilai» height remove fill ↔ height≤min remove fill := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold rootAllocation; grind

theorem intersection (height : Nat) (remove : Nat) (fill : Nat) : (rootAllocation «rabbi-meir» height remove fill ↔ ¬rootAllocation «rabbi-yehudah-b-ilai» height remove fill) ↔ min remove fill<height ∧ height≤max remove fill := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold rootAllocation; grind

end Talmud.RootAllocation
