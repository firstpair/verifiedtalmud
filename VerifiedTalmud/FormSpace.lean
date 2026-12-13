import VerifiedTalmud.Catalog

namespace Talmud.FormSpace
open Catalog
set_option autoImplicit false

def space (p : Person) (h w d f : Prop) := p=«shmuel-(amora)» ∧ h ∧ w ∧ d ∧ f

theorem extra (h w d f : Prop) (a : h ∧ w ∧ d) : ¬space «shmuel-(amora)» h w d f ↔ ¬f := by
  unfold space at *
  grind

theorem merge (h w d f : Prop) : space «shmuel-(amora)» h w d f ↔ space «shmuel-(amora)» h w True True ∧ space «shmuel-(amora)» True True d f := by
  unfold space at *
  grind

end Talmud.FormSpace
