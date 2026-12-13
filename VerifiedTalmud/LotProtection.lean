import VerifiedTalmud.Catalog

namespace Talmud.LotProtection
open Catalog
set_option autoImplicit false

def protections (p : Person) (m w h : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬w ∧ (¬m → ¬h))

theorem scopeTest (m w h : Prop) (x : protections «rabbi-yochanan-b-napacha» m w h) (a : h) : m ∧ ¬w := by
  unfold protections at *
  grind

theorem difference (w h : Prop) : (protections «rabbi-yochanan-b-napacha» True w h ∧ ¬protections «rabbi-yochanan-b-napacha» False w h) ↔ ¬w ∧ h := by
  unfold protections at *
  grind

end Talmud.LotProtection
