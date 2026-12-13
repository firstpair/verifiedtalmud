import VerifiedTalmud.Catalog

namespace Talmud.RipeUnits
open Catalog

/- SOURCE: Bava Kamma 55b:6.
MODELING: Assume a uniform unit valuation in whole coins. Extend Shimon’s ripe-produce examples by addition to batches of one and two seah. -/

def value (p : Person) (one two price : Nat) := if p=«shimon-bar-yochai» then (one+2*two)*price else 0

theorem pack (a b u : Nat) : value «shimon-bar-yochai» (a+2) b u=value «shimon-bar-yochai» a (b+1) u := by
  unfold value; have h : a+2+2*b=a+2*(b+1) := by omega
  rw [h]

theorem add (a b c d u : Nat) : value «shimon-bar-yochai» (a+c) (b+d) u=value «shimon-bar-yochai» a b u+value «shimon-bar-yochai» c d u := by
  simp [value, Nat.add_mul, Nat.mul_add]; omega

end Talmud.RipeUnits
