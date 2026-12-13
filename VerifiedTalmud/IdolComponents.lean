import VerifiedTalmud.Catalog

namespace Talmud.IdolComponents
open Catalog
set_option autoImplicit false

def analogy (p : Person) (s c h : Prop) := p=«rabbah-b-nachmani» ∧ ((s → ¬h) ∧ c)

theorem consistent (s : Prop) (x : s) : analogy «rabbah-b-nachmani» s True False ∧ ¬analogy «rabbah-b-nachmani» s True True := by
  unfold analogy at *
  grind

theorem failure (s c h : Prop) (x : s) : ¬analogy «rabbah-b-nachmani» s c h ↔ ¬c ∨ h := by
  unfold analogy at *
  grind

end Talmud.IdolComponents
