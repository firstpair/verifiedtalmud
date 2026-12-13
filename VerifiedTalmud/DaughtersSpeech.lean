import VerifiedTalmud.Catalog

namespace Talmud.DaughtersSpeech
open Catalog
set_option autoImplicit false

def protection (p : Person) (y w l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬w ∧ (l ↔ ¬y))

theorem distinguish (y w l : Prop) (x : protection «rabbi-yochanan-b-napacha» y w l) : (y ↔ ¬l) ∧ ¬w ∧ ¬protection «rabbi-yochanan-b-napacha» (¬y) w l := by
  unfold protection at *
  grind

theorem shared (w : Prop) : (protection «rabbi-yochanan-b-napacha» True w False ∧ protection «rabbi-yochanan-b-napacha» False w True) ↔ ¬w := by
  unfold protection at *
  grind

end Talmud.DaughtersSpeech
