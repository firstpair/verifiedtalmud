import VerifiedTalmud.Catalog

namespace Talmud.TravelSignal
open Catalog

/- SOURCE: Yoma 68b:8.
MODELING: Use Judah’s three-mil indicator with a common time unit and one mil in each direction. Allow the two travelers to have different steady paces. -/

def enough (p : Person) (escort journey wait : Nat) := p=«rabbi-yehudah-b-ilai» ∧ 3*journey≤2*escort+wait

theorem equal (u w : Nat) : enough «rabbi-yehudah-b-ilai» u u w ↔ u≤w := by
  unfold enough at *
  grind

theorem slower (u d w : Nat) : enough «rabbi-yehudah-b-ilai» u (u+d) w ↔ u+3*d≤w := by
  unfold enough at *
  grind

end Talmud.TravelSignal
