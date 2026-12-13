import VerifiedTalmud.Catalog

namespace Talmud.ImmediateTithes
open Catalog
set_option autoImplicit false

def tithes (p : Person) (b x y : Nat) := p=«rabbi-meir» ∧ x=10*b ∧ y=9*b

theorem reconstruct (b x y : Nat) (h : tithes «rabbi-meir» b x y) : x-y=b ∧ x+y=19*b := by
  unfold tithes at *
  grind

theorem criterion (x y : Nat) : tithes «rabbi-meir» (x-y) x y ↔ 9*x=10*y := by
  unfold tithes at *
  grind

end Talmud.ImmediateTithes
