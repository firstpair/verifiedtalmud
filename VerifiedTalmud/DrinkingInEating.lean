import VerifiedTalmud.Catalog

namespace Talmud.DrinkingInEating
open Catalog
set_option autoImplicit false

def covered (w e d : Prop) := (d ∨ (w ∧ e))

theorem gap (e d : Prop) : (covered True e d ∧ ¬covered False e d) ↔ e ∧ ¬d := by
  unfold covered at *
  grind

theorem absorb (w e d : Prop) (x : covered w e d) : (covered True e d ∧ (covered False e d ↔ d)) ∧ (covered w True d) := by
  unfold covered at *
  grind

end Talmud.DrinkingInEating
