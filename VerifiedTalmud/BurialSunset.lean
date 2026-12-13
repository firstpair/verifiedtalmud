import VerifiedTalmud.Catalog

namespace Talmud.BurialSunset
open Catalog
set_option autoImplicit false

def earlier (p : Person) (t s : Nat) := p=«rabbah-b-rav-huna» ∧ (t<s)

theorem separation (a b s : Nat) (x : earlier «rabbah-b-rav-huna» a s) (y : ¬ earlier «rabbah-b-rav-huna» b s) : a<b ∧ b-a=(s-a)+(b-s) := by
  unfold earlier at *
  grind

theorem feasible (a b s : Nat) (x : earlier «rabbah-b-rav-huna» a s) (h : s<b) : 2≤b-a ∧ ¬ earlier «rabbah-b-rav-huna» b s := by
  unfold earlier at *
  grind

end Talmud.BurialSunset
