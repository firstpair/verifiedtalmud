import VerifiedTalmud.Catalog

namespace Talmud.PairedPurchases
open Catalog
set_option autoImplicit false

def sufficient (p : Person) (u a : Nat) := (p=«rav-pappa» ∨ p=«rav-ashi») ∧ u≤a

theorem allocation (u a b : Nat) (x : a+b=u) : sufficient «rav-pappa» u a ↔ b=0 := by
  have distinct : «rav-pappa» ≠ «rav-ashi» := by decide
  unfold sufficient at *
  grind

theorem parallel (u a b : Nat) (x : a+b=u) (k : 0<b) : ¬sufficient «rav-ashi» u a ∧ ¬sufficient «rav-pappa» u a ∧ sufficient «rav-ashi» u (a+b) := by
  have distinct : «rav-pappa» ≠ «rav-ashi» := by decide
  unfold sufficient at *
  grind

end Talmud.PairedPurchases
