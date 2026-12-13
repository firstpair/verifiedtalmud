import VerifiedTalmud.Catalog

namespace Talmud.WindowedPrayer
open Catalog
set_option autoImplicit false

def place (p : Person) (h w f : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (h ∧ w ∧ (h → ¬f))

theorem outside (h w f : Prop) (x : place «rabbi-yochanan-b-napacha» h w f) : ¬f ∧ ¬place «rabbi-yochanan-b-napacha» h w True := by
  unfold place at *
  grind

theorem difference (h w f : Prop) (x : h ∨ f) (y : ¬f) : ¬place «rabbi-yochanan-b-napacha» h w f ↔ ¬w := by
  unfold place at *
  grind

end Talmud.WindowedPrayer
