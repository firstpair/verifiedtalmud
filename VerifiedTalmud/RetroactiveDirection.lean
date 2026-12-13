import VerifiedTalmud.Catalog

namespace Talmud.RetroactiveDirection
open Catalog
set_option autoImplicit false

def precedent (i f x : Prop) := (¬i ∧ (x → f))

theorem changed (i f x : Prop) (h : precedent i f x) (a : x) : ¬(i ↔ f) ∧ ¬(f → i) := by
  unfold precedent at *
  grind

theorem direction (i f x : Prop) (h : precedent i f x) : (i → f) ∧ ¬(i ∧ ¬f) := by
  unfold precedent at *
  grind

end Talmud.RetroactiveDirection
