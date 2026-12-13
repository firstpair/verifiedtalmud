import VerifiedTalmud.Catalog

namespace Talmud.LiquidStorage
open Catalog
set_option autoImplicit false

def measure (p : Person) (n q u : Nat) (s : Prop) := p=«shimon-bar-yochai» ∧ ((s ∧ u≤n) ∨ (¬s ∧ q≤n))

theorem gap (n q u : Nat) : (measure «shimon-bar-yochai» n q u True ∧ ¬measure «shimon-bar-yochai» n q u False) ↔ u≤n ∧ n<q := by
  unfold measure at *
  grind

theorem reverse (n q u : Nat) (x : u≤q) : (measure «shimon-bar-yochai» n q u False → measure «shimon-bar-yochai» n q u True) ∧ (¬measure «shimon-bar-yochai» n q u True → n<u) := by
  unfold measure at *
  grind

end Talmud.LiquidStorage
