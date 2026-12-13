import VerifiedTalmud.Catalog

namespace Talmud.SpousalTransfer
open Catalog
set_option autoImplicit false

def sales (p : Person) (w b h : Prop) := p=«rebbi-hiyya-b-marius» ∧ (w ∧ (b ∨ h))

theorem buyer (w : Prop) : (sales «rebbi-hiyya-b-marius» w True False ∧ sales «rebbi-hiyya-b-marius» w False True) ↔ w := by
  unfold sales at *
  grind

theorem contrast : sales «rebbi-hiyya-b-marius» True True False ∧ ¬sales «rebbi-hiyya-b-marius» False False False := by
  unfold sales at *
  grind

end Talmud.SpousalTransfer
