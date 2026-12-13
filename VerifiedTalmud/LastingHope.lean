import VerifiedTalmud.Catalog

namespace Talmud.LastingHope
open Catalog
set_option autoImplicit false

def support (p : Person) (y w t : Prop) := p=«rabbi-nehorai» ∧ ((w → y) ∧ t)

theorem oldAge (y w t : Prop) (x : support «rabbi-nehorai» y w t) (h : ¬y) : ¬w ∧ ¬(t → w) := by
  unfold support at *
  grind

theorem capacity (y t : Prop) : (support «rabbi-nehorai» y True t ∧ support «rabbi-nehorai» y False t) ↔ y ∧ t := by
  unfold support at *
  grind

end Talmud.LastingHope
