import VerifiedTalmud.Catalog

namespace Talmud.DonkeyDirection
open Catalog
set_option autoImplicit false

def route (p : Person) (d r : Prop) := p=«shmuel-(amora)» ∧ ((r ↔ ¬d))

theorem compare (d r : Prop) (x : route «shmuel-(amora)» d r) : (r ∨ d) ∧ ¬(r ∧ d) := by
  unfold route at *
  grind

theorem uniform (r : Prop) : ¬(route «shmuel-(amora)» True r ∧ route «shmuel-(amora)» False r) := by
  unfold route at *
  grind

end Talmud.DonkeyDirection
