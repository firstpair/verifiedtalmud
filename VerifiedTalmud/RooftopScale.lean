import VerifiedTalmud.Catalog

namespace Talmud.RooftopScale
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 9:1:8.
MODELING: Compare Shmuel's two-seah-area limit with Rav’s two explicit larger examples. Assume only that one kor of area exceeds two in these units. Do not infer a maximum for Rav. -/

def ceiling (p : Person) (area : Nat) := p=«shmuel-(amora)» ∧ area≤2

def examples (p : Person) (area : Nat) (kor : Nat) := p=rav ∧ (area=kor ∨ area=2*kor)

theorem distinctScales (area : Nat) (kor : Nat) : kor>2 → examples rav area kor → ¬ceiling «shmuel-(amora)» area := by
  unfold ceiling examples at *
  grind

theorem leastSizeNeeded (kor : Nat) : (¬ceiling «shmuel-(amora)» kor ∧ ¬ceiling «shmuel-(amora)» (2*kor)) ↔ kor>2 := by
  unfold ceiling at *
  grind

end Talmud.RooftopScale
