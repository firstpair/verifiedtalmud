import VerifiedTalmud.Catalog

namespace Talmud.DyeAlternatives
open Catalog
set_option autoImplicit false

def support (h f a : Prop) := ((a → h ∨ f))

theorem rescue (h f : Prop) (x : support h f True) (y : ¬f) : h ∧ ¬support False f True := by
  unfold support at *
  grind

theorem alternative (f : Prop) : (support True f True ∧ support False f True) ↔ f := by
  unfold support at *
  grind

end Talmud.DyeAlternatives
