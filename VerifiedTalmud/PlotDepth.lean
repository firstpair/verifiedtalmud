import VerifiedTalmud.Catalog

namespace Talmud.PlotDepth
open Catalog
set_option autoImplicit false

def clause (p : Person) (d h : Prop) := p=«rav-dimi-of-nehardea» ∧ d ∧ h

theorem limit (d h : Prop) (a : d) : ¬clause «rav-dimi-of-nehardea» d h ↔ ¬h := by
  unfold clause at *
  grind

theorem independent (d h : Prop) (h1 : clause «rav-dimi-of-nehardea» d h) : d ∧ ¬clause «rav-dimi-of-nehardea» d False ∧ h := by
  unfold clause at *
  grind

end Talmud.PlotDepth
