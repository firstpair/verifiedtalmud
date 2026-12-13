import VerifiedTalmud.Catalog

namespace Talmud.SonCredibility
open Catalog
set_option autoImplicit false

def route (p : Person) (d f : Prop) := p=«shmuel-(amora)» ∧ d → f

theorem counter (d f : Prop) : ¬route «shmuel-(amora)» d f ↔ d ∧ ¬f := by
  unfold route at *
  grind

theorem converse (f : Prop) : route «shmuel-(amora)» True f ∧ route «shmuel-(amora)» False f ↔ f := by
  unfold route at *
  grind

end Talmud.SonCredibility
