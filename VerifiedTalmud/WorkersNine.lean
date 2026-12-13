import VerifiedTalmud.Catalog

namespace Talmud.WorkersNine
open Catalog
set_option autoImplicit false

def pattern (p : Person) (e c : Nat) := p=«rabbi-abun-jerusalem» ∧ (e=9 ∧ c=1 ∨ e=1 ∧ c=9)

theorem total (e c : Nat) (x : pattern «rabbi-abun-jerusalem» e c) : e+c=10 ∧ e≠c ∧ ¬(e=10 ∨ c=10) := by
  unfold pattern at *
  grind

theorem identify (e c : Nat) (x : pattern «rabbi-abun-jerusalem» e c) : (e<c ↔ c=e+8) ∧ pattern «rabbi-abun-jerusalem» c e := by
  unfold pattern at *
  grind

end Talmud.WorkersNine
