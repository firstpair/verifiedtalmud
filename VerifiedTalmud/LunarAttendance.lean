import VerifiedTalmud.Catalog

namespace Talmud.LunarAttendance
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 4:4:6.
MODELING: Treat Samuel’s ten as a quorum minimum. Compare the size of a larger crowd as a proposed reference class, without attributing a larger quorum to Simon. -/

def enough (p : Person) (n : Nat) := p=«shmuel-(amora)» ∧ n≥10

theorem crowd (n others : Nat) : enough «shmuel-(amora)» n ∧ n < 10 + others ↔ n ≥ 10 ∧ n - 10 < others := by
  unfold enough at *
  grind

theorem join (n k : Nat) : enough «shmuel-(amora)» (n+k) ↔ 10-n ≤ k := by
  unfold enough at *
  grind

end Talmud.LunarAttendance
