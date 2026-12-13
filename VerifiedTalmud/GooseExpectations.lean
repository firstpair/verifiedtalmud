import VerifiedTalmud.Catalog

namespace Talmud.GooseExpectations
open Catalog
set_option autoImplicit false

def interpretation (p : Person) (s d w h : Prop) := p=«rav-ashi» ∧ ((d → s) ∧ (s → w) ∧ (d → h))

theorem both (s d w h : Prop) (a : interpretation «rav-ashi» s d w h) (e : d) : w ∧ h := by
  unfold interpretation at *
  grind

theorem weaker : interpretation «rav-ashi» True False True False ∧ interpretation «rav-ashi» True False True True := by
  unfold interpretation at *
  grind

end Talmud.GooseExpectations
