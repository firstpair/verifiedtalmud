import VerifiedTalmud.Catalog

namespace Talmud.IntermediateGap
open Catalog
set_option autoImplicit false

def admit (p : Person) (h w : Nat) := p=«rebbi-ulla» ∧ (h<3 ∨ (h<4 ∧ w≤10))

theorem sensitive (h a b : Nat) (x : a≤10) (y : 10<b) : (admit «rebbi-ulla» h a ∧ ¬ admit «rebbi-ulla» h b) ↔ 3≤h ∧ h<4 := by
  unfold admit at *
  grind

theorem recover (h w : Nat) (x : admit «rebbi-ulla» h w) (y : 10<w) : h<3 ∧ admit «rebbi-ulla» h (w+w) := by
  unfold admit at *
  grind

end Talmud.IntermediateGap
