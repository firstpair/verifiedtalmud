import VerifiedTalmud.Catalog

namespace Talmud.RedemptionStatus
open Catalog
set_option autoImplicit false

def requiredBy (p : Person) (certain : Prop) :=
  certain ∨ p = «rabbi-yehudah-b-ilai»
def permitted (p : Person) (certain : Prop) :=
  p = «rav-chisda» ∧ ¬certain

theorem overlap (c : Prop) :
    requiredBy «rabbi-yehudah-b-ilai» c ∧ permitted «rav-chisda» c ↔
    requiredBy «rabbi-yehudah-b-ilai» c ∧ ¬requiredBy «shimon-bar-yochai» c := by
  simp [requiredBy,permitted, show «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» by decide]

theorem exclusion (c : Prop) :
    ¬(requiredBy «shimon-bar-yochai» c ∧ permitted «rav-chisda» c) := by
  simp [requiredBy,permitted, show «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» by decide]

end Talmud.RedemptionStatus
