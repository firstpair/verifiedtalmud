import VerifiedTalmud.Catalog

namespace Talmud.ShadeRoute
open Catalog
set_option autoImplicit false

def fits (p : Person) (alternative prominent hurry : Bool) :=
  p = «rav-sheshet» ∧ alternative = false ∧ hurry = prominent

theorem explanation (a p : Bool) :
    fits «rav-sheshet» a p true ↔ a = false ∧ p = true := by
  simp [fits]

theorem speed_not_permission (f : Bool → Prop) :
    ¬∀ a p, fits «rav-sheshet» a p p ↔ f p := by
  intro h
  have x := h false true
  have y := h true true
  simp [fits] at x y
  exact y x

end Talmud.ShadeRoute
