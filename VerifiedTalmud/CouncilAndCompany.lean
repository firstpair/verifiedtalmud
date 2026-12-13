import VerifiedTalmud.Catalog

namespace Talmud.CouncilAndCompany
open Catalog
set_option autoImplicit false

def recovery (p : Person) (r w : Prop) := p=«rabbi-ila-jerusalem» ∧ (r → w)

theorem distinguish (r w : Prop) (a : recovery «rabbi-ila-jerusalem» r w) (h : r ∨ ¬w) : (r ↔ w) ∧ ¬(r ∧ ¬w) := by
  unfold recovery at *
  grind

theorem notEnough (w : Prop) : (recovery «rabbi-ila-jerusalem» True w ∧ recovery «rabbi-ila-jerusalem» False w) ↔ w := by
  unfold recovery at *
  grind

end Talmud.CouncilAndCompany
