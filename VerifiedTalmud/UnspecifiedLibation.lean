import VerifiedTalmud.Catalog

namespace Talmud.UnspecifiedLibation
open Catalog
set_option autoImplicit false

def floorMet (p : Person) (wine : Prop) (n : Nat) :=
  1 ≤ n ∧ ((wine ∨ p = «rabi») → 3 ≤ n)

theorem oilGap (n : Nat) :
    (1 ≤ n ∧ ¬floorMet «rabi» False n) ↔ n = 1 ∨ n = 2 := by
  simp [floorMet]
  omega

theorem jointMinimum (wine oil : Nat) (w : floorMet «rabi» True wine)
    (o : floorMet «rabi» False oil) :
    6 ≤ wine + oil ∧ (wine + oil = 6 ↔ wine = 3 ∧ oil = 3) := by
  simp [floorMet] at w o
  omega

end Talmud.UnspecifiedLibation
