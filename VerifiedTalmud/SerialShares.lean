import VerifiedTalmud.Catalog

namespace Talmud.SerialShares
open Catalog
set_option autoImplicit false

def shares (p : Person) (n v a b : Nat) := p=«shimon-bar-yochai» ∧ (n=2*v ∧ v=2*a ∧ a=2*b)

theorem conservation (n v a b : Nat) (x : shares «shimon-bar-yochai» n v a b) : v+a+b+b=n ∧ v=4*b := by
  unfold shares at *
  grind

theorem exampleShares (v a b : Nat) (x : shares «shimon-bar-yochai» 200 v a b) : b=25 ∧ v+a=150 ∧ b+b=a := by
  unfold shares at *
  grind

end Talmud.SerialShares
