import VerifiedTalmud.Catalog

namespace Talmud.GrapeStages
open Catalog
set_option autoImplicit false

def stages (p : Person) (n : Nat) (t a : Prop) := p=«shimon-bar-yochai» ∧ ((a ↔ (t ∧ 2≤n) ∨ (¬t ∧ 1≤n)))

theorem epoch (n : Nat) (a b : Prop) (x : stages «shimon-bar-yochai» n True a) (y : stages «shimon-bar-yochai» n False b) : (¬a ∧ b ↔ n=1) ∧ (a → b) := by
  unfold stages at *
  grind

theorem shift (n : Nat) (a : Prop) (x : stages «shimon-bar-yochai» n False a) : stages «shimon-bar-yochai» (n+1) True a ∧ (¬a ↔ n=0) := by
  unfold stages at *
  grind

end Talmud.GrapeStages
