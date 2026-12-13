import VerifiedTalmud.Catalog

namespace Talmud.FeastSilence
open Catalog
set_option autoImplicit false

def silence (p : Person) (d a : Prop) := p=«bar-kamtza» ∧ ((¬d → a))

theorem inference (d a : Prop) (h : ¬d) : (silence «bar-kamtza» d a ↔ a) ∧ ¬silence «bar-kamtza» d False := by
  unfold silence at *
  grind

theorem alternative (d a : Prop) (b : Prop) (h : ¬d) (x : ¬a) : ((¬d → a ∨ b) ↔ b) ∧ ¬silence «bar-kamtza» d a := by
  unfold silence at *
  grind

end Talmud.FeastSilence
