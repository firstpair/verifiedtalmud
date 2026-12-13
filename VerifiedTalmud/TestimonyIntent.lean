import VerifiedTalmud.Catalog

namespace Talmud.TestimonyIntent
open Catalog
set_option autoImplicit false

def denial (p : Person) (w l i : Prop) := p=«abaye» ∧ ((l → w) ∧ (l → i))

theorem defense (w l i : Prop) (x : denial «abaye» w l i) (y : w) (z : ¬i) : ¬l ∧ ¬(w → l) := by
  unfold denial at *
  grind

theorem limits (w i : Prop) : (denial «abaye» w True i ∧ denial «abaye» w False i) ↔ w ∧ i := by
  unfold denial at *
  grind

end Talmud.TestimonyIntent
