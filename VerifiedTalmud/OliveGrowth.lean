import VerifiedTalmud.Catalog

namespace Talmud.OliveGrowth
open Catalog
set_option autoImplicit false

def olive (p : Person) (g m : Nat) := p=«rav-huna» ∧ 3*g<m

theorem threshold (g m : Nat) (x : olive «rav-huna» g m) : 0<m-g ∧ g+g<m-g := by
  unfold olive at *
  grind

theorem later (g m k : Nat) (x : olive «rav-huna» g m) : ¬olive «rav-huna» (g+k) m ↔ m-3*g≤3*k := by
  unfold olive at *
  grind

end Talmud.OliveGrowth
