import VerifiedTalmud.Catalog

namespace Talmud.CowAndFodder
open Catalog
set_option autoImplicit false

def parable (p : Person) (f k b : Prop) := p=«rabbi-oshaya» ∧ (k ∧ (k → f) ∧ (f → ¬b))

theorem responsibility (f k b : Prop) (x : parable «rabbi-oshaya» f k b) : f ∧ ¬b := by
  unfold parable at *
  grind

theorem limit (f k b : Prop) (x : parable «rabbi-oshaya» f k b) (i : Prop) (h : i → b) : ¬i ∧ ¬(k → i) := by
  unfold parable at *
  grind

end Talmud.CowAndFodder
