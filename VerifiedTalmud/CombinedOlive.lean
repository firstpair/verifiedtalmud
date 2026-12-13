import VerifiedTalmud.Catalog

namespace Talmud.CombinedOlive
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 7:12:2.
MODELING: Use Joshua ben Levi’s report of Bar Pedaya on hands. Express one olive in positive subdivisions. -/

def reaches (r p : Person) (u a b : Nat) := r=«rabbi-yehoshua-b-levi» ∧ p=«bar-pedaiah» ∧ u≤a+b

theorem remaining (u a b : Nat) : reaches «rabbi-yehoshua-b-levi» «bar-pedaiah» u a b ↔ u-a≤b := by
  unfold reaches at *
  grind

theorem combine (u : Nat) (h : u>1) : reaches «rabbi-yehoshua-b-levi» «bar-pedaiah» u (u-1) 1 ∧ ¬reaches «rabbi-yehoshua-b-levi» «bar-pedaiah» u (u-1) 0 ∧ ¬reaches «rabbi-yehoshua-b-levi» «bar-pedaiah» u 0 1 := by
  unfold reaches at *
  grind

end Talmud.CombinedOlive
