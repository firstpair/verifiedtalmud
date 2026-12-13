import VerifiedTalmud.Catalog

namespace Talmud.LocalDepletion
open Catalog
set_option autoImplicit false

def versions (p : Person) (o j r : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (o ∧ (j ↔ ¬r))

theorem reversal (o j r : Prop) (x : versions «rabbi-yehudah-b-ilai» o j r) : (r → ¬j) ∧ (¬r → j) := by
  unfold versions at *
  grind

theorem strict (o j r : Prop) (x : versions «rabbi-yehudah-b-ilai» o j r) (h : r → j) : j ∧ ¬r := by
  unfold versions at *
  grind

end Talmud.LocalDepletion
