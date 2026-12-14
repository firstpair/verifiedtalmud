import VerifiedTalmud.Catalog

namespace Talmud.ThisDayRestriction
open Catalog
set_option autoImplicit false

def reading (p : Person) (d f a : Prop) := p=«joshua» ∧ (d ∧ ¬f ∧ (¬f → a))

theorem result (d f a : Prop) (x : reading «joshua» d f a) : d ∧ a ∧ d≠f := by
  unfold reading at *
  grind

theorem contrast (d f a : Prop) (x : d → f) : ¬reading «joshua» d f a ∧ ¬reading «joshua» d f True := by
  unfold reading at *
  grind

end Talmud.ThisDayRestriction
