import VerifiedTalmud.Catalog

namespace Talmud.FabricDerivation
open Catalog
set_option autoImplicit false

def derive (m l e q : Prop) := ((q ↔ m ∧ (l ∨ e)))

theorem need (m l q z : Prop) (x : derive m l True q) (y : derive m l False z) : (q ∧ ¬z ↔ m ∧ ¬l) ∧ (z → q) := by
  unfold derive at *
  grind

theorem larger (m e q : Prop) (x : derive m True e q) : ((¬q ↔ ¬m) ∧ (q → derive m False True True)) := by
  unfold derive at *
  grind

end Talmud.FabricDerivation
