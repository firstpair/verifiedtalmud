import VerifiedTalmud.Catalog

namespace Talmud.ResidualStake
open Catalog
set_option autoImplicit false

def fallback (p : Person) (d m : Prop) := p=«rava» ∧ d ∧ ¬m

theorem route (d m : Prop) (h : fallback «rava» d m) : ¬fallback «rava» d (¬m) ∧ ¬fallback «rava» (¬d) m ∧ d := by
  unfold fallback at *
  grind

theorem possibility (d m : Prop) : (fallback «rava» d m ∨ d ∧ m) ↔ d := by
  unfold fallback at *
  grind

end Talmud.ResidualStake
