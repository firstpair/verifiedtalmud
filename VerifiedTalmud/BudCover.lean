import VerifiedTalmud.Catalog

namespace Talmud.BudCover
open Catalog
set_option autoImplicit false

def bud (p : Person) (f r g : Prop) := p=«rabbi-yose-b-chalafta» ∧ (f ∧ (f → r) ∧ ¬g)

theorem difference (f r g : Prop) (x : bud «rabbi-yose-b-chalafta» f r g) : r ∧ ¬(r → g) := by
  unfold bud at *
  grind

theorem extent (f r g a : Prop) (x : bud «rabbi-yose-b-chalafta» f r g) : ¬((r ↔ a) ∧ (g ↔ a)) ∧ (r → ¬g) := by
  unfold bud at *
  grind

end Talmud.BudCover
