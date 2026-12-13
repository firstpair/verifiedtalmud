import VerifiedTalmud.Catalog

namespace Talmud.FlourScreens
open Catalog
set_option autoImplicit false

def meets (p : Person) (screens required : Nat) :=
  p = «shimon-bar-yochai» ∧ required ≤ screens

theorem balance (a b c : Nat) (total : a+b+c = 36)
    (o : meets «shimon-bar-yochai» 13 a) (l : meets «shimon-bar-yochai» 12 b) (t : meets «shimon-bar-yochai» 11 c) :
    a = 13 ∧ b = 12 ∧ c = 11 := by
  unfold meets at *
  grind

theorem redistribute :
    meets «shimon-bar-yochai» 12 12 ∧ meets «shimon-bar-yochai» 13 13 ∧ meets «shimon-bar-yochai» 11 11 ∧
    ¬meets «shimon-bar-yochai» 12 13 := by
  unfold meets at *
  grind

end Talmud.FlourScreens
