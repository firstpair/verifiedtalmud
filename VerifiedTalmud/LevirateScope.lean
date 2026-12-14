import VerifiedTalmud.Catalog

namespace Talmud.LevirateScope
open Catalog

/- SOURCE: Yevamot 19a:6–9.
MODELING: Compare the proposed two-brother restriction of Shimon’s chronological rule with an unrestricted reading. Eligible means the alternatives are available. Simultaneity is left open. -/

def general (p : Person) (birth : Nat) (marriage : Nat) (eligible : Prop) := p=«shimon-bar-yochai» ∧ (birth<marriage → ¬eligible) ∧ (marriage<birth → eligible)

def narrow (p : Person) (brothers : Nat) (birth : Nat) (marriage : Nat) (eligible : Prop) := p=«shimon-bar-yochai» ∧ (brothers=2 → ((birth<marriage → ¬eligible) ∧ (marriage<birth → eligible)))

theorem preciseDifference (brothers : Nat) (birth : Nat) (marriage : Nat) (eligible : Prop) : 1≤brothers → brothers≤2 → (narrow «shimon-bar-yochai» brothers birth marriage eligible ∧ ¬general «shimon-bar-yochai» birth marriage eligible ↔ brothers=1 ∧ ((birth<marriage ∧ eligible) ∨ (marriage<birth ∧ ¬eligible))) := by
  unfold general narrow at *
  grind

theorem recovery (brothers : Nat) (birth : Nat) (marriage : Nat) (eligible : Prop) : brothers=2 → birth≠marriage → narrow «shimon-bar-yochai» brothers birth marriage eligible → (eligible ↔ marriage<birth) := by
  unfold narrow at *
  grind

end Talmud.LevirateScope
