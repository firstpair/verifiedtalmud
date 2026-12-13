import VerifiedTalmud.Catalog

namespace Talmud.BalsamQuestion
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 7:2:1.
MODELING: Compare independent units of balsam and roses. Count only units subject to the sabbatical rule, without mixing them or inferring removal from that rule. -/

def bound (p : Option Person) (rose sap : Nat) := if p=some «shimon-bar-yochai» then rose else rose+sap

theorem injective (a b c d : Nat) : (bound none a b = bound none c d ∧ bound (some «shimon-bar-yochai») a b = bound (some «shimon-bar-yochai») c d) ↔ a=c ∧ b=d := by
  simp [bound] <;> omega

theorem transfer (a b n : Nat) (h : n≤a) : bound none (a-n) (b+n) = bound none a b ∧ bound (some «shimon-bar-yochai») (a-n) (b+n) + n = bound (some «shimon-bar-yochai») a b := by
  simp [bound] <;> omega

end Talmud.BalsamQuestion
