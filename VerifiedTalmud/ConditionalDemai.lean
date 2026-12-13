import VerifiedTalmud.Catalog

namespace Talmud.ConditionalDemai
open Catalog
set_option autoImplicit false

def conditional (p : Person) (m e d : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((e ↔ m) ∧ (d ↔ ¬m))

theorem exclusive (m e d : Prop) (x : conditional «rabbi-yochanan-b-napacha» m e d) : (e ↔ ¬d) ∧ ¬(e ∧ d) := by
  unfold conditional at *
  grind

theorem switch (m e d : Prop) (x : conditional «rabbi-yochanan-b-napacha» m e d) : conditional «rabbi-yochanan-b-napacha» (¬m) d e ∧ ¬conditional «rabbi-yochanan-b-napacha» (¬m) e d := by
  unfold conditional at *
  grind

end Talmud.ConditionalDemai
