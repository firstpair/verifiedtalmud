import VerifiedTalmud.Catalog

namespace Talmud.EqualLitigants
open Catalog

/- SOURCE: Shevuot 45a:1–2.
MODELING: Meir’s division with both parties suspect. Work in units allowing equal shares. The alternative return of the oath is not interpreted here. -/

def splitSum (p : Person) (total : Nat) (left : Nat) (right : Nat) := p=«rabbi-meir» ∧ (left+right=total ∧ left=right)

theorem criterion (total : Nat) (left : Nat) (right : Nat) (h : splitSum «rabbi-meir» total left right) : total=2*left ∧ total=2*right := by
  unfold splitSum at *
  grind

theorem consequence (total : Nat) (left : Nat) (right : Nat) (x y : Nat) (h : splitSum «rabbi-meir» total left right) (k : splitSum «rabbi-meir» total x y) : x=left ∧ y=right := by
  unfold splitSum at *
  grind

end Talmud.EqualLitigants
