import VerifiedTalmud.Catalog

namespace Talmud.NestAsymmetry
open Catalog
set_option autoImplicit false

def obligation (_m y : Prop) := ¬y

theorem distinguish (m y : Prop) : ¬(obligation m y ↔ obligation y m) ↔ ¬(m ↔ y) := by
  unfold obligation at *
  grind

theorem joint (m y : Prop) : (obligation m y ∧ ¬obligation y m) ↔ m ∧ ¬y := by
  unfold obligation at *
  grind

end Talmud.NestAsymmetry
