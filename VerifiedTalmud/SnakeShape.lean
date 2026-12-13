import VerifiedTalmud.Catalog

namespace Talmud.SnakeShape
open Catalog
set_option autoImplicit false

def beam (p : Person) (s q b : Prop) := p=«shmuel-(amora)» ∧ (b ↔ q ∨ s)

theorem contrast (s q : Prop) : (beam «shmuel-(amora)» s q True ∧ ¬beam «shmuel-(amora)» s q False) ↔ s ∨ q := by
  unfold beam at *
  grind

theorem removal (s q : Prop) : (beam «shmuel-(amora)» s q True ∧ ¬beam «shmuel-(amora)» False q True) ↔ s ∧ ¬q := by
  unfold beam at *
  grind

end Talmud.SnakeShape
