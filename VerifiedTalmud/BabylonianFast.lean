import VerifiedTalmud.Catalog

namespace Talmud.BabylonianFast
open Catalog
set_option autoImplicit false

def publicFast (p : Person) (b t : Prop) := p=«shmuel-(amora)» ∧ (¬b ∨ t)

theorem necessary (b t : Prop) (h : publicFast «shmuel-(amora)» b t) (a : b) : t ∧ ¬ publicFast «shmuel-(amora)» b (¬t) := by
  unfold publicFast at *
  grind

theorem outside (t : Prop) : (publicFast «shmuel-(amora)» False t ∧ ¬ publicFast «shmuel-(amora)» True t) ↔ ¬t := by
  unfold publicFast at *
  grind

end Talmud.BabylonianFast
