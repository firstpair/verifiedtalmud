import VerifiedTalmud.Catalog

namespace Talmud.DirectedWitness
open Catalog
set_option autoImplicit false

def specified (p : Person) (i n g : Prop) := p=«shmuel-(amora)» ∧ i ∧ (n ∨ g)

theorem different (i n g : Prop) : (specified «shmuel-(amora)» i n g ∧ ¬specified «shmuel-(amora)» i False g) ↔ i ∧ n ∧ ¬g := by
  unfold specified at *
  grind

theorem group (i g : Prop) (h : specified «shmuel-(amora)» i False g) : specified «shmuel-(amora)» i True False ∧ ¬specified «shmuel-(amora)» i False False := by
  unfold specified at *
  grind

end Talmud.DirectedWitness
