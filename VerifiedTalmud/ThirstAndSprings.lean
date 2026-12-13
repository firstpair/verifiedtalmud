import VerifiedTalmud.Catalog

namespace Talmud.ThirstAndSprings
open Catalog
set_option autoImplicit false

def advice (p : Person) (w i : Prop) := (p=«rabbi-hanina-b-pappa» ∨ p=«rabbi-chanina-b-chama») ∧ (w ↔ i)

theorem parallel (w i j : Prop) (a : advice «rabbi-hanina-b-pappa» w i) (b : advice «rabbi-chanina-b-chama» w j) : i ↔ j := by
  have distinct : «rabbi-hanina-b-pappa» ≠ «rabbi-chanina-b-chama» := by decide
  unfold advice at *
  grind

theorem compare (u v i j : Prop) (a : advice «rabbi-hanina-b-pappa» u i) (b : advice «rabbi-chanina-b-chama» v j) (d : ¬(i ↔ j)) : u ↔ ¬v := by
  have distinct : «rabbi-hanina-b-pappa» ≠ «rabbi-chanina-b-chama» := by decide
  unfold advice at *
  grind

end Talmud.ThirstAndSprings
