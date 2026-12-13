import VerifiedTalmud.Catalog

namespace Talmud.SixthArrival
open Catalog

/- SOURCE: Shabbat 89a:6.
MODELING: In Joshua ben Levi’s narrative compare interpretations of the beginning of the sixth hour and six completed hours on the same day. Start clock at zero. Do not fix an ascent date. -/

def arrival (r who : Person) (u ticks : Nat) := r=«rabbi-yehoshua-b-levi» ∧ who=«moses» ∧ ticks=5*u

theorem difference (u n : Nat) (h : arrival «rabbi-yehoshua-b-levi» «moses» u n) : 6*u-n=u := by
  unfold arrival at *
  grind

theorem inside (u n k : Nat) (h : arrival «rabbi-yehoshua-b-levi» «moses» u n) : n+k<6*u ↔ k<u := by
  unfold arrival at *
  grind

end Talmud.SixthArrival
