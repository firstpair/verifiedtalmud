import VerifiedTalmud.Catalog

namespace Talmud.PastOath
open Catalog
set_option autoImplicit false

def control (p : Person) (l f : Prop) := p=«shmuel-(amora)» ∧ (l → f)

theorem thirdParty (l f : Prop) (x : control «shmuel-(amora)» l f) (k : ¬f) : ¬l ∧ control «shmuel-(amora)» False f := by
  unfold control at *
  grind

theorem limit (f : Prop) : (control «shmuel-(amora)» True f ∧ control «shmuel-(amora)» False f) ↔ f := by
  unfold control at *
  grind

end Talmud.PastOath
