import VerifiedTalmud.Catalog

namespace Talmud.PartnerSignature
open Catalog
set_option autoImplicit false

def independent (p : Person) (w x y : Nat) := p=«rav» ∧ (x≠y ∧ x≠w ∧ y≠w)

theorem pair (w x y : Nat) (h : independent «rav» w x y) : independent «rav» w y x ∧ ¬independent «rav» w w y ∧ ¬independent «rav» w x w := by
  unfold independent at *
  grind

theorem choice (w x y t : Nat) (h : independent «rav» w x y) : (independent «rav» w t y ↔ t≠w ∧ t≠y) ∧ (t=w → t≠x ∧ t≠y) := by
  unfold independent at *
  grind

end Talmud.PartnerSignature
