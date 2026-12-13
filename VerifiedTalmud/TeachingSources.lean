import VerifiedTalmud.Catalog

namespace Talmud.TeachingSources
open Catalog
set_option autoImplicit false

def teachers (p : Person) (r g t : Nat) := p=«rav-chisda» ∧ (1<r ∧ g=1 ∧ r≤t ∧ g≤t)

theorem split (r g t : Nat) (x : teachers «rav-chisda» r g t) : g<r ∧ 2≤t := by
  unfold teachers at *
  grind

theorem minimum (r g t : Nat) (x : teachers «rav-chisda» r g t) (y : t=2) : r=t ∧ r=g+1 := by
  unfold teachers at *
  grind

end Talmud.TeachingSources
