import VerifiedTalmud.Catalog

namespace Talmud.BlankRelease
open Catalog
set_option autoImplicit false

def spaces (p : Person) (h w t d f : Prop) := p=«shmuel-(amora)» ∧ h ∧ w ∧ t ∧ d ∧ f

theorem supplement (h w t d f : Prop) (h1 : h ∧ w ∧ t ∧ d) : ¬spaces «shmuel-(amora)» h w t d f ↔ ¬f := by
  unfold spaces at *
  grind

theorem groups (h w t d f : Prop) : spaces «shmuel-(amora)» h w t d f ↔ spaces «shmuel-(amora)» h w t True True ∧ spaces «shmuel-(amora)» True True True d f := by
  unfold spaces at *
  grind

end Talmud.BlankRelease
