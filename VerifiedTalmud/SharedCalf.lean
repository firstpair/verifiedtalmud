import VerifiedTalmud.Catalog

namespace Talmud.SharedCalf
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 10:2:3.
MODELING: Shimon’s thirteen include the collective calf. Compare objects with counting each tribe’s associations. -/

def counted (p : Person) (separate : Nat) (shared : Nat) (total : Nat) := p=«shimon-bar-yochai» ∧ total=13 ∧ total=separate+shared ∧ shared=1

theorem tribalAllotment (separate : Nat) (shared : Nat) (total : Nat) : counted «shimon-bar-yochai» separate shared total → separate=12 := by
  unfold counted at *
  grind

theorem countingTwice (separate : Nat) (shared : Nat) (total : Nat) : counted «shimon-bar-yochai» separate shared total → separate+12*shared=total+11 := by
  unfold counted at *
  grind

end Talmud.SharedCalf
