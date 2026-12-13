import VerifiedTalmud.Catalog

namespace Talmud.FiveUncertain
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 11:3:1–2.
MODELING: Five uncertain families use four releases and one levirate union per widow. Add independent repetitions of the five-family arrangement. -/

def fiveUncertain (groups : Nat) (releases : Nat) (unions : Nat) := releases=4*(5*groups) ∧ unions=5*groups

theorem criterion (groups : Nat) (releases : Nat) (unions : Nat) (h : fiveUncertain groups releases unions) : releases=20*groups ∧ releases+unions=25*groups := by
  unfold fiveUncertain at *
  grind

theorem consequence (groups : Nat) (releases : Nat) (unions : Nat) (h : fiveUncertain groups releases unions) : releases-unions=15*groups := by
  unfold fiveUncertain at *
  grind

end Talmud.FiveUncertain
