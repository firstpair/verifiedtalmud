import VerifiedTalmud.Catalog

namespace Talmud.ShofarObjection
open Catalog
set_option autoImplicit false

def challenge (p : Person) (n d h : Prop) := p=«rebbi-eleazar-b-rebbi-eleazar» ∧ ((n → d) ∧ (h → ¬d))

theorem conflict (n d h : Prop) (x : challenge «rebbi-eleazar-b-rebbi-eleazar» n d h) : ¬(n ∧ h) := by
  unfold challenge at *
  grind

theorem unsettled : challenge «rebbi-eleazar-b-rebbi-eleazar» False True False ∧ challenge «rebbi-eleazar-b-rebbi-eleazar» False False False := by
  unfold challenge at *
  grind

end Talmud.ShofarObjection
