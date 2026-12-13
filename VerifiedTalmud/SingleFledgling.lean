import VerifiedTalmud.Catalog

namespace Talmud.SingleFledgling
open Catalog
set_option autoImplicit false

def nest (p : Person) (e f : Nat) := p=«rava» ∧ (1≤e+f)

theorem one (e f : Nat) : (nest «rava» e f ∧ ¬(2≤e+f)) ↔ (e=1 ∧ f=0) ∨ (e=0 ∧ f=1) := by
  unfold nest at *
  grind

theorem removal (e f : Nat) (x : nest «rava» e f) (y : 0<e) : ¬nest «rava» (e-1) f ↔ e=1 ∧ f=0 := by
  unfold nest at *
  grind

end Talmud.SingleFledgling
