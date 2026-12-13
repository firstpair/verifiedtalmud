import VerifiedTalmud.Catalog

namespace Talmud.DemandForm
open Catalog
set_option autoImplicit false

def oath (p : Person) (t d : Prop) := p=«shmuel-(amora)» ∧ (¬t ∨ d)

theorem contrast (d : Prop) : (oath «shmuel-(amora)» False d ∧ ¬oath «shmuel-(amora)» True d) ↔ ¬d := by
  unfold oath at *
  grind

theorem demand (t d : Prop) (x : ¬oath «shmuel-(amora)» t d) : t ∧ oath «shmuel-(amora)» t True ∧ oath «shmuel-(amora)» False d := by
  unfold oath at *
  grind

end Talmud.DemandForm
