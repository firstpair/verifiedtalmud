import VerifiedTalmud.Catalog

namespace Talmud.TentSuccession
open Catalog
set_option autoImplicit false

def warning (p : Person) (r i j : Prop) := p=«rabbi-abahu» ∧ ((¬r → i) ∧ (i → j))

theorem contrary (r i j : Prop) (x : warning «rabbi-abahu» r i j) (h : ¬j) : r ∧ ¬i := by
  unfold warning at *
  grind

theorem later (j : Prop) : warning «rabbi-abahu» True False j ∧ (warning «rabbi-abahu» False False j → False) := by
  unfold warning at *
  grind

end Talmud.TentSuccession
