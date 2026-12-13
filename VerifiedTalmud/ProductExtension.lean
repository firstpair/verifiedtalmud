import VerifiedTalmud.Catalog

namespace Talmud.ProductExtension
open Catalog
set_option autoImplicit false

def extension (p : Person) (s c h : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (c ∧ (h ↔ s))

theorem difference (s c h : Prop) (x : extension «rabbi-yochanan-b-napacha» s c h) : (c ∧ ¬h ↔ ¬s) ∧ (h → c) := by
  unfold extension at *
  grind

theorem scope (s c h : Prop) (x : extension «rabbi-yochanan-b-napacha» s c h) : extension «rabbi-yochanan-b-napacha» (¬s) c (¬h) ∧ ¬extension «rabbi-yochanan-b-napacha» (¬s) c h := by
  unfold extension at *
  grind

end Talmud.ProductExtension
