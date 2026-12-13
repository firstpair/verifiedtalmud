import VerifiedTalmud.Catalog

namespace Talmud.OrchardEntitlement
open Catalog
set_option autoImplicit false

def ground (p : Person) (trees : Nat) :=
  trees = 3 ∨ (trees = 2 ∧ p = «rabbi-meir»)

theorem inference (n : Nat) (q : Person) (h : q ≠ «rabbi-meir») :
    (ground «rabbi-meir» n ∧ ¬ground q n) ↔ n = 2 := by
  simp [ground, h]
  omega

def buyerGrowth (roots : Prop) (n : Nat) := ¬roots ∨ n = 3

theorem rootsOnly (n : Nat) (r : Prop) :
    (ground «rabbi-meir» n ∧ ¬buyerGrowth r n) ↔ n = 2 ∧ r := by
  simp [ground, buyerGrowth]
  grind

end Talmud.OrchardEntitlement
