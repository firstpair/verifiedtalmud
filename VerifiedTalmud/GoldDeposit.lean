import VerifiedTalmud.Catalog

namespace Talmud.GoldDeposit
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 7:2:4.
MODELING: Use Ishmael son of Yose’s half already disbursed and Hiyya’s acceptance of the earlier order while redirecting the balance. Work in divisible units. -/

def initial (p : Person) (total : Nat) (paid : Nat) := p=«rabbi-yishmael-b-yose» ∧ 2*paid=total

def later (p : Person) (total : Nat) (paid : Nat) (balance : Nat) := p=«rabbi-chiyya» ∧ paid+balance=total

theorem equalPortions (total : Nat) (paid : Nat) (balance : Nat) : initial «rabbi-yishmael-b-yose» total paid → later «rabbi-chiyya» total paid balance → balance=paid ∧ 2*balance=total := by
  unfold initial later at *
  grind

theorem noFullSecondAward (total : Nat) (paid : Nat) (balance : Nat) : initial «rabbi-yishmael-b-yose» total paid → later «rabbi-chiyya» total paid balance → total>0 → paid+total>total ∧ total-balance=paid := by
  unfold initial later at *
  grind

end Talmud.GoldDeposit
