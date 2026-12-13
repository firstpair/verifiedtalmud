import VerifiedTalmud.Catalog

namespace Talmud.TenthGuard
open Catalog

/- SOURCE: Niddah 72b:13–14.
MODELING: Restrict the positive rulings to the last three numbered days in the eleven-day textual scheme. No inference about actual individual circumstances. -/

def guard (p : Person) (day : Nat) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (9≤day ∧ day≤10)) ∨ (p=«rabbi-shimon-b-lakish» ∧ (day=9))

theorem contrast (day : Nat) : guard «rabbi-yochanan-b-napacha» day ∧ ¬guard «rabbi-shimon-b-lakish» day ↔ day=10 := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold guard; grind

theorem intersection (day : Nat) : 9≤day ∧ day≤11 ∧ ¬guard «rabbi-yochanan-b-napacha» day ∧ ¬guard «rabbi-shimon-b-lakish» day ↔ day=11 := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold guard; grind

end Talmud.TenthGuard
