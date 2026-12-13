import VerifiedTalmud.Catalog

namespace Talmud.BirdVoices
open Catalog
set_option autoImplicit false

def rain (p : Person) (v s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (v ∧ s)

theorem location (v s : Prop) (h : rain «rabbi-yochanan-b-napacha» v s) : ¬rain «rabbi-yochanan-b-napacha» (¬v) s ∧ ¬rain «rabbi-yochanan-b-napacha» v (¬s) := by
  unfold rain at *
  grind

theorem switch (v s : Prop) : (rain «rabbi-yochanan-b-napacha» v s ∨ rain «rabbi-yochanan-b-napacha» (¬v) s) ↔ s := by
  unfold rain at *
  grind

end Talmud.BirdVoices
