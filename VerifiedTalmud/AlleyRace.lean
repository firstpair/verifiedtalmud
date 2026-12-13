import VerifiedTalmud.Catalog

namespace Talmud.AlleyRace
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 6:2:1.
MODELING: Compare the two reported instructions by completion time. Use strict precedence without assuming that work and moving vessels coincide. -/

def report (p : Person) (vessels : Nat) (neighbor : Nat) := p=«rabban-gamliel» ∧ vessels<neighbor

def alternative (p : Person) (work : Nat) (neighbor : Nat) := p=«rabbi-yehudah-b-ilai» ∧ work<neighbor

theorem commonDeadline (vessels : Nat) (work : Nat) (neighbor : Nat) : report «rabban-gamliel» vessels neighbor ∧ alternative «rabbi-yehudah-b-ilai» work neighbor ↔ max vessels work<neighbor := by
  unfold report alternative at *
  grind

theorem divergentTiming (vessels : Nat) (work : Nat) (neighbor : Nat) : alternative «rabbi-yehudah-b-ilai» work neighbor → ¬report «rabban-gamliel» vessels neighbor → work<vessels := by
  unfold report alternative at *
  grind

end Talmud.AlleyRace
