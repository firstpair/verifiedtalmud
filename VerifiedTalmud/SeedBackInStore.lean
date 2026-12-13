import VerifiedTalmud.Catalog
/-! 91b:2. Abaye restores the ordinary threshold on return to storage regardless of visibility. -/
namespace Talmud.SeedBackInStore
open Catalog

def counted (p : Person) (stored visible : Bool) (amount minimum : Nat) :=
  if p = «abaye» ∧ stored then minimum ≤ amount else visible = true ∨ minimum ≤ amount
theorem erased (v w : Bool) (a m : Nat) : counted «abaye» true v a m ↔ counted «abaye» true w a m := by simp [counted]
theorem difference (a m : Nat) :
    (counted «abaye» false true a m ∧ ¬ counted «abaye» true true a m) ↔ a < m := by simp [counted]

end Talmud.SeedBackInStore
