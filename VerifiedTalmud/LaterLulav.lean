import VerifiedTalmud.Catalog

namespace Talmud.LaterLulav
open Catalog
set_option autoImplicit false

def later (p : Person) (d b s : Prop) := p=«shmuel-(amora)» ∧ (b ↔ d) ∧ (s ↔ b)

theorem collision (d b s : Prop) (x : later «shmuel-(amora)» d b s) : ¬(b ∧ ¬s) ∧ (¬s ↔ ¬d) := by
  unfold later at *
  grind

theorem reply (d : Prop) : later «shmuel-(amora)» d False False ↔ ¬d := by
  unfold later at *
  grind

end Talmud.LaterLulav
