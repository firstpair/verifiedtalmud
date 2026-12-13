import VerifiedTalmud.Catalog

namespace Talmud.ReplacedShutters
open Catalog
set_option autoImplicit false

def shutter (p : Person) (r o j : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((¬r → ¬o) ∧ (¬o → ¬j))

theorem reason (r o j : Prop) (x : shutter «rabbi-yochanan-b-napacha» r o j) : (j → r) ∧ (¬r → ¬j) := by
  unfold shutter at *
  grind

theorem limits (r j : Prop) : (shutter «rabbi-yochanan-b-napacha» r True j ∧ shutter «rabbi-yochanan-b-napacha» r False j) ↔ r ∧ ¬j := by
  unfold shutter at *
  grind

end Talmud.ReplacedShutters
