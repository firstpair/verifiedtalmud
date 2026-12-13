import VerifiedTalmud.Catalog

namespace Talmud.CompetingShopPractices
open Catalog

/- SOURCE: Bava Metzia 60a:13.
MODELING: Model Rabbi Yehuda's two restrictions jointly. The Sages allow the gifts and commend a price reduction. Use a single comparable price, without generalizing to other commercial rules. -/

def strict (p : Person) (price : Nat) (market : Nat) (gifts : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬gifts ∧ market≤price

def commended (price : Nat) (market : Nat) := price<market

theorem independentObstacle (price : Nat) (market : Nat) (gifts : Prop) : ¬commended price market → (¬strict «rabbi-yehudah-b-ilai» price market gifts ↔ gifts) := by
  unfold strict commended at *
  grind

theorem smallestRestoration (price : Nat) (market increase : Nat) : price<market → (strict «rabbi-yehudah-b-ilai» (price+increase) market False ↔ market-price≤increase) := by
  unfold strict at *
  grind

end Talmud.CompetingShopPractices
