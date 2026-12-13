import VerifiedTalmud.Catalog

namespace Talmud.SplitRemoval
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 4:8:4.
MODELING: Zeira’s report on the two fifty-seah baskets. Express the three alternatives in half-seah units. -/

def choice (p : Person) (left : Nat) (right : Nat) := p=«rav-zera» ∧ ((left=2 ∧ right=0) ∨ (left=0 ∧ right=2) ∨ (left=1 ∧ right=1))

theorem completeness (left : Nat) (right : Nat) : choice «rav-zera» left right ↔ left+right=2 := by
  unfold choice at *
  grind

theorem mixedChoice (left : Nat) (right : Nat) : choice «rav-zera» left right → left>0 → right>0 → left=right := by
  unfold choice at *
  grind

end Talmud.SplitRemoval
