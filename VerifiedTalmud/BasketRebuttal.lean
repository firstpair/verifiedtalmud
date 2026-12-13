import VerifiedTalmud.Catalog

namespace Talmud.BasketRebuttal
open Catalog
set_option autoImplicit false

def distinguish (a o : Prop) := (¬a ∨ ¬o)

theorem fruitCase (a o : Prop) (h : a) : (distinguish a o ↔ ¬o) ∧ ¬distinguish a True := by
  unfold distinguish at *
  grind

theorem independence (a o : Prop) : (distinguish a o ∧ ¬ distinguish True o) ↔ ¬a ∧ o := by
  unfold distinguish at *
  grind

end Talmud.BasketRebuttal
