import VerifiedTalmud.Catalog

namespace Talmud.ChestPriority
open Catalog

/- SOURCE: Yoma 64a:14–15.
MODELING: Use Yose’s numbered baskets. Assume each three-seah basket is exhausted before the next is used. Do not transfer this precedence to simultaneously available objects. -/

def remainder (p : Person) (used : Nat) := if p=«rabbi-yose-b-chalafta» then 9-used else 0

theorem last (n : Nat) : 0<remainder «rabbi-yose-b-chalafta» n ∧ remainder «rabbi-yose-b-chalafta» n≤3 ↔ 6≤n ∧ n≤8 := by
  simp [remainder]; omega

theorem step (n : Nat) (h : remainder «rabbi-yose-b-chalafta» n≥3) : remainder «rabbi-yose-b-chalafta» n-remainder «rabbi-yose-b-chalafta» (n+3)=3 := by
  simp [remainder] at *; omega

end Talmud.ChestPriority
