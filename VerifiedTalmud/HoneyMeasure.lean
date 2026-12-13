import VerifiedTalmud.Catalog

namespace Talmud.HoneyMeasure
open Catalog

/- SOURCE: Shabbat 77b:5.
MODELING: Ashi leaves open the honey quantity for Sabbath carrying. Compare the primary portion with the whole including an additional margin, in like units. -/

def honeyMeasure (p : Person) (quantity : Nat) (main : Nat) (margin : Nat) := p=«rav-ashi» ∧ (main≤quantity ∧ quantity<main+margin)

theorem criterion (quantity : Nat) (main : Nat) (margin : Nat) (h : honeyMeasure «rav-ashi» quantity main margin) : 0<margin := by
  unfold honeyMeasure at *
  grind

theorem consequence (main : Nat) (margin : Nat) : honeyMeasure «rav-ashi» main main margin ↔ 0<margin := by
  unfold honeyMeasure at *
  grind

end Talmud.HoneyMeasure
