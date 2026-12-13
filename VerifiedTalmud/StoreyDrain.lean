import VerifiedTalmud.Catalog

namespace Talmud.StoreyDrain
open Catalog
set_option autoImplicit false

def upper (p : Person) (strength direct : Prop) (construction : Bool) :=
  p=«rabbi-yose-b-chalafta» ∧ (if construction then ¬strength else direct)

theorem same (s d : Prop) : (upper «rabbi-yose-b-chalafta» s d true ↔ upper «rabbi-yose-b-chalafta» s d false) ↔ (s ↔ ¬d) := by
  unfold upper at *
  grind

theorem separate (d : Prop) : (upper «rabbi-yose-b-chalafta» False d true ∧ ¬upper «rabbi-yose-b-chalafta» False d false) ↔ ¬d := by
  unfold upper at *
  grind

end Talmud.StoreyDrain
