import VerifiedTalmud.Catalog

namespace Talmud.BasketMeals
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 16:4:1–2.
MODELING: Compare Yose’s allowance with the single-body response. Count one nonempty basket alongside separately counted meals. No inference on separate baskets. -/

def fits (p : Person) (n : Nat) := p=«rabbi-yose-b-chalafta» ∧ n≤3

theorem gap (a n : Nat) : fits «rabbi-yose-b-chalafta» (a+1) ∧ ¬fits «rabbi-yose-b-chalafta» (a+n) ↔ a≤2 ∧ 3<a+n := by
  unfold fits at *
  grind

theorem large (n : Nat) (h : 3<n) : fits «rabbi-yose-b-chalafta» (2+1) ∧ ¬fits «rabbi-yose-b-chalafta» (2+n) := by
  unfold fits at *
  grind

end Talmud.BasketMeals
