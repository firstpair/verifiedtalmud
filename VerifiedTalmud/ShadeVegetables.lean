import VerifiedTalmud.Catalog

namespace Talmud.ShadeVegetables
open Catalog
set_option autoImplicit false

def shade (p : Person) (r l f : Prop) := p=«rabbi-yose-b-chalafta» ∧ (r ∧ ¬l ∧ ¬f)

theorem dispute (r l f : Prop) : (r ∧ ¬l ∧ ¬shade «rabbi-yose-b-chalafta» r l f) ↔ r ∧ ¬l ∧ f := by
  unfold shade at *
  grind

theorem irrelevant (r l : Prop) : (shade «rabbi-yose-b-chalafta» r l True ↔ shade «rabbi-yose-b-chalafta» r l False) ↔ ¬r ∨ l := by
  unfold shade at *
  grind

end Talmud.ShadeVegetables
