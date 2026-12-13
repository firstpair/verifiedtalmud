import VerifiedTalmud.Catalog

namespace Talmud.SanctuaryRates
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 4:5:1–2.
MODELING: Generalize the three and four examples to the higher quantity per fixed price. Compare the stated payment policies under successful acceptance with a nonnegative delay. Keep price and timing independent. -/

def units (agreed market : Nat) := max agreed market
def paidAt (p : Person) (delivery lag : Nat) :=
  if p = «shimon-bar-yochai» then delivery else delivery + lag

theorem leastProtection (x y z : Nat) :
    units x y ≤ z ↔ x ≤ z ∧ y ≤ z := by
  unfold units
  omega

theorem exchange (x y : Nat) : units x y = units y x ∧
    (units x y > x ↔ y > x) := by
  unfold units
  omega

theorem difference (delivery lag : Nat) :
    paidAt «shimon-bar-yochai» delivery lag < delivery + lag ↔ 0 < lag := by
  simp [paidAt]

theorem twoGains (a m d l : Nat) :
    (units a m > a ∧ paidAt «shimon-bar-yochai» d l < d + l) ↔
      m > a ∧ l > 0 := by
  rw [difference, (exchange a m).2]

end Talmud.SanctuaryRates
