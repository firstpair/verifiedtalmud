import VerifiedTalmud.Catalog

namespace Talmud.FeeRemission
open Catalog
set_option autoImplicit false

def fee (p : Person) (w h : Prop) := p=«shmuel-(amora)» ∧ (h ↔ ¬w)

theorem recover (w h : Prop) (h₁ : fee «shmuel-(amora)» w h) : (¬h ↔ w) ∧ ¬(w ∧ h) := by
  unfold fee at *
  grind

theorem contrast (w h x y : Prop) (a : fee «shmuel-(amora)» w h) (b : fee «shmuel-(amora)» x y) : (h ↔ y) ↔ (w ↔ x) := by
  unfold fee at *
  grind

end Talmud.FeeRemission
