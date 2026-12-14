import VerifiedTalmud.Catalog

namespace Talmud.ConditionalSurplus
open Catalog

/- SOURCE: Ketubot 106b:4–5.
MODELING: Abbahu's court condition in monetary units with repair needs taking precedence. Vessels measures the available surplus, not actual expenditure. -/

def balance (p : Person) (funds : Nat) (cost : Nat) (vessels : Nat) := p=«rabbi-abahu» ∧ vessels=funds-cost

theorem positiveProvision (funds : Nat) (cost : Nat) (vessels : Nat) : balance «rabbi-abahu» funds cost vessels → (0<vessels ↔ cost<funds) := by
  unfold balance at *
  grind

theorem breakEven (funds : Nat) (cost : Nat) (vessels : Nat) : balance «rabbi-abahu» funds cost vessels → cost≤funds → cost+vessels=funds := by
  unfold balance at *
  grind

end Talmud.ConditionalSurplus
