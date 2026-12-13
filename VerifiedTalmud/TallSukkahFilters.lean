import VerifiedTalmud.Catalog

namespace Talmud.TallSukkahFilters
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 1:1:1.
MODELING: Only heights of at least one cubit already meeting the minimum handbreadth test are considered. Retain all three independent filters in comparing Yehuda’s upper-height exception. -/

def yehuda (p : Person) (walls : Nat) (sun : Nat) (shade : Nat) := p=«rabbi-yehudah-b-ilai» ∧ 3≤walls ∧ sun≤shade

def ordinary (cubits : Nat) (walls : Nat) (sun : Nat) (shade : Nat) := cubits≤20 ∧ 3≤walls ∧ sun≤shade

theorem isolatingHeight (cubits : Nat) (walls : Nat) (sun : Nat) (shade : Nat) : yehuda «rabbi-yehudah-b-ilai» walls sun shade ∧ ¬ordinary cubits walls sun shade ↔ 20<cubits ∧ 3≤walls ∧ sun≤shade := by
  unfold yehuda ordinary at *
  grind

theorem oneWallShort (cubits : Nat) (walls : Nat) (sun : Nat) (shade : Nat) : 20<cubits → sun=shade → (¬yehuda «rabbi-yehudah-b-ilai» walls sun shade ∧ yehuda «rabbi-yehudah-b-ilai» (walls+1) sun shade ↔ walls=2) := by
  unfold yehuda at *
  grind

end Talmud.TallSukkahFilters
