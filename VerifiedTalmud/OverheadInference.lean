import VerifiedTalmud.Catalog

namespace Talmud.OverheadInference
open Catalog
set_option autoImplicit false

def reading (p : Person) (e l r : Prop) := p=«rava» ∧ ((e → ¬l) ∧ (r → l))

theorem reject (e l r : Prop) (h : reading «rava» e l r) (k : e) : ¬r ∧ ¬l := by
  unfold reading at *
  grind

theorem compatible (e : Prop) : reading «rava» e True True ↔ ¬e := by
  unfold reading at *
  grind

end Talmud.OverheadInference
