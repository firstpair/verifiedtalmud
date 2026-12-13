import VerifiedTalmud.Catalog

namespace Talmud.ServiceVesselTests
open Catalog
set_option autoImplicit false

def requirements (p : Person) (w f i : Prop) := p=«shmuel-(amora)» ∧ (w ∧ f ∧ i)

theorem repair (w f i : Prop) (x : ¬requirements «shmuel-(amora)» w f i) : (requirements «shmuel-(amora)» True f i ↔ ¬w ∧ f ∧ i) ∧ (requirements «shmuel-(amora)» w True i ↔ w ∧ ¬f ∧ i) := by
  unfold requirements at *
  grind

theorem double (w f i : Prop) (x : requirements «shmuel-(amora)» True f i) (y : requirements «shmuel-(amora)» w True i) : requirements «shmuel-(amora)» w f i ∧ requirements «shmuel-(amora)» w f True := by
  unfold requirements at *
  grind

end Talmud.ServiceVesselTests
