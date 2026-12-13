import VerifiedTalmud.Catalog

namespace Talmud.GrainWindow
open Catalog

/- SOURCE: Menachot 66a:4.
MODELING: Shimon ben Elazar’s reconciliation. Model new-grain availability as one suffix of the seven festival days. Count elapsed unavailable days, keeping the whole festival fixed. -/

def compatible (p : Person) (lost : Nat) := p=«rabbi-shimon-b-elazar» ∧ 7-lost=6

theorem unique (n : Nat) : compatible «rabbi-shimon-b-elazar» n ↔ n=1 := by
  unfold compatible at *
  grind

theorem later (n d : Nat) (h : compatible «rabbi-shimon-b-elazar» n) (hd : 0<d) : 7-(n+d)<6 := by
  unfold compatible at *
  grind

end Talmud.GrainWindow
