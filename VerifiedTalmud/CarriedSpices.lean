import VerifiedTalmud.Catalog

namespace Talmud.CarriedSpices
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 10:3:2.
MODELING: Abun cites Elazar on the flask at the belt. Count four distinct items, one in each hand, one on the arm, and the flask. Assume one item per position. -/

def capacity (reporter source : Person) (hands arm belt : Nat) := if reporter=«rabbi-abun-jerusalem» ∧ source=«rabbi-elazar-b-pedat» then hands+arm+belt else 0

theorem belt (b : Nat) : 4≤capacity «rabbi-abun-jerusalem» «rabbi-elazar-b-pedat» 2 1 b ↔ 0<b := by
  simp [capacity]; omega

theorem tight (h a b : Nat) (x : h≤2) (y : a≤1) (z : b≤1) : 4≤capacity «rabbi-abun-jerusalem» «rabbi-elazar-b-pedat» h a b ↔ h=2 ∧ a=1 ∧ b=1 := by
  simp [capacity]; omega

end Talmud.CarriedSpices
