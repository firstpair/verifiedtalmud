import VerifiedTalmud.Catalog

namespace Talmud.SellerInterest
open Catalog
set_option autoImplicit false

def standing (p : Person) (w g b : Prop) := p=«abaye» ∧ (w ∨ b ∧ g)

theorem difference (w g : Prop) : standing «abaye» w g True ∧ ¬standing «abaye» w g False ↔ ¬w ∧ g := by
  unfold standing at *
  grind

theorem common (w g : Prop) : standing «abaye» w g True ∧ standing «abaye» w g False ↔ w := by
  unfold standing at *
  grind

end Talmud.SellerInterest
