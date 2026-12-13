import VerifiedTalmud.Catalog

namespace Talmud.CompensationHeads
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 8:2:2.
MODELING: Count medical costs and lost earnings in the cited complication case only. Compare Shimon’s joint award with the medical-cost-only position. -/

def award (p : Person) (care lost : Nat) := if p=«shimon-bar-yochai» then care+lost else care

theorem extra (c n : Nat) : award «shimon-bar-yochai» c n-c=n := by
  simp [award]

theorem redistribute (c n d : Nat) : award «shimon-bar-yochai» (c+d) n=award «shimon-bar-yochai» c (d+n) := by
  simp [award,Nat.add_assoc]

end Talmud.CompensationHeads
