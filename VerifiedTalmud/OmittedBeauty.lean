import VerifiedTalmud.Catalog

namespace Talmud.OmittedBeauty
open Catalog
set_option autoImplicit false

def listing (p : Person) (b h l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((l → h) ∧ (b ∧ h → l))

theorem omission (b h l : Prop) (x : listing «rabbi-yochanan-b-napacha» b h l) (y : ¬l) (z : b) : ¬h := by
  unfold listing at *
  grind

theorem possible (h l : Prop) (x : ¬h) (y : ¬l) : listing «rabbi-yochanan-b-napacha» True h l ∧ listing «rabbi-yochanan-b-napacha» False h l := by
  unfold listing at *
  grind

end Talmud.OmittedBeauty
