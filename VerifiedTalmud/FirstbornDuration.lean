import VerifiedTalmud.Catalog

namespace Talmud.FirstbornDuration
open Catalog

/- SOURCE: Zevachim 57a:6–10.
MODELING: Compare Tarfon’s answer with Yose the Galilean’s proposed analogy. Index the initial day, intervening night and following day by zero, one and two. Do not present the objection as a final ruling. -/

def allowed (p : Person) (period : Nat) :=
 (p=«rabbi-tarfon» ∧ (period≤2)) ∨ (p=«rabbi-yose-hagelili» ∧ (period≤1))

theorem contrast (period : Nat) : allowed «rabbi-tarfon» period ∧ ¬allowed «rabbi-yose-hagelili» period ↔ period=2 := by
  have ne : «rabbi-tarfon» ≠ «rabbi-yose-hagelili» := by decide
  unfold allowed; grind

theorem intersection (period : Nat) : allowed «rabbi-yose-hagelili» period ↔ allowed «rabbi-tarfon» (period+1) := by
  have ne : «rabbi-tarfon» ≠ «rabbi-yose-hagelili» := by decide
  unfold allowed; grind

end Talmud.FirstbornDuration
