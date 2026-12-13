import VerifiedTalmud.Catalog

namespace Talmud.CookedTurnips
open Catalog
set_option autoImplicit false

def earth (p : Person) (z r : Prop) := p=«shmuel-(amora)» ∧ z ∧ r

theorem reports (r : Prop) : (earth «shmuel-(amora)» True r ∧ ¬earth «shmuel-(amora)» False r) ↔ r := by
  unfold earth at *
  grind

theorem challenge (a b : Prop) : (¬earth «shmuel-(amora)» True a ∧ earth «shmuel-(amora)» True b) ↔ ¬a ∧ b := by
  unfold earth at *
  grind

end Talmud.CookedTurnips
