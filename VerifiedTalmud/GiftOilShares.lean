import VerifiedTalmud.Catalog

namespace Talmud.GiftOilShares
open Catalog

/- SOURCE: Zevachim 91b:1.
MODELING: Treat the handful and edible remainder in Shmuel’s account of Tarfon’s voluntary oil offering as a complete partition in equal units. No quantity for a handful is specified. -/

def shares (reporter authority : Person) (n h r : Nat) := reporter=«shmuel-(amora)» ∧ authority=«rabbi-tarfon» ∧ 0<h ∧ n=h+r

theorem whenSomethingRemains (total : Nat) (handful : Nat) (remainder : Nat) : shares «shmuel-(amora)» «rabbi-tarfon» total handful remainder → (0<remainder ↔ handful<total) := by
  unfold shares at *
  grind

theorem marginalAllocation (total : Nat) (handful : Nat) (remainder : Nat) : shares «shmuel-(amora)» «rabbi-tarfon» total handful remainder → ∀ d r : Nat, shares «shmuel-(amora)» «rabbi-tarfon» (total+d) handful r → r=remainder+d := by
  unfold shares at *
  grind

end Talmud.GiftOilShares
