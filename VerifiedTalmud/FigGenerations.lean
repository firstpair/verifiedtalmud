import VerifiedTalmud.Catalog

namespace Talmud.FigGenerations
open Catalog
set_option autoImplicit false

/- Year numbers are consecutive. Formation is year one of each cycle. -/
def white (formed : Nat) := formed + 2
def persian (p : Person) (formed ripe : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ ripe = formed + 1

theorem separation (n : Nat) :
    ¬persian «rabbi-yehudah-b-ilai» n (white n) ∧
    persian «rabbi-yehudah-b-ilai» (n+1) (white n) := by simp [white,persian]

theorem shared_harvest (w p : Nat) :
    persian «rabbi-yehudah-b-ilai» p (white w) ↔ p = w + 1 := by
  simp [white,persian]
  omega

theorem calendar (year ripe : Nat) (h : year % 7 = 0)
    (hp : persian «rabbi-yehudah-b-ilai» year ripe) :
    ripe % 7 = 1 ∧ white year % 7 = 2 := by
  unfold white
  unfold persian at hp
  omega

end Talmud.FigGenerations
