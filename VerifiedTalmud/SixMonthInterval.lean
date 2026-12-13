import VerifiedTalmud.Catalog

namespace Talmud.SixMonthInterval
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 1:2:10.
MODELING: Joshua ben Levi’s interval of six months is modeled in whole elapsed months from a known initial transition. No individual status is inferred. -/

def sixMonthInterval (p : Person) (start : Nat) (finish : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (finish=start+6)

theorem criterion (start : Nat) (finish : Nat) (h : sixMonthInterval «rabbi-yehoshua-b-levi» start finish) : start=finish-6 ∧ 6≤finish := by
  unfold sixMonthInterval at *
  grind

theorem consequence (start : Nat) (finish : Nat) (h : sixMonthInterval «rabbi-yehoshua-b-levi» start finish) (x y : Nat) (k : sixMonthInterval «rabbi-yehoshua-b-levi» x y) : finish-y=start-x := by
  unfold sixMonthInterval at *
  grind

end Talmud.SixMonthInterval
