import VerifiedTalmud.Catalog

namespace Talmud.HornCriterion
open Catalog
set_option autoImplicit false

def sign (p : Person) (branched layered round grooves : Prop) :=
  p=«rabbi-dosa» ∧ (branched ∨ layered ∧ round ∧ grooves)

theorem decisive (b l r g : Prop) : (sign «rabbi-dosa» b l r g ∧ ¬sign «rabbi-dosa» b l r False) ↔ ¬b ∧ l ∧ r ∧ g := by
  unfold sign at *
  grind

theorem infer (b l r g : Prop) (h : sign «rabbi-dosa» b l r g) (n : ¬l ∨ ¬r ∨ ¬g) : b ∧ sign «rabbi-dosa» b False False False := by
  unfold sign at *
  grind

end Talmud.HornCriterion
