import VerifiedTalmud.Catalog

namespace Talmud.BudClassification
open Catalog
set_option autoImplicit false

def fruit (p : Person) (f n a : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((f → a) ∧ (a → n))

theorem extension (f n a : Prop) (x : fruit «rabbi-yose-b-chalafta» f n a) (y : n ∧ ¬a) : ¬f ∧ ¬fruit «rabbi-yose-b-chalafta» True n a := by
  unfold fruit at *
  grind

theorem asymmetry (n : Prop) : (fruit «rabbi-yose-b-chalafta» True n True ∧ fruit «rabbi-yose-b-chalafta» False n False) ↔ n := by
  unfold fruit at *
  grind

end Talmud.BudClassification
