import VerifiedTalmud.Catalog

namespace Talmud.LandShown
open Catalog
set_option autoImplicit false

def territory (p : Person) (s t e : Prop) := p=«shmuel-(amora)» ∧ ((s → t) ∧ (e → ¬t))

theorem excluded (s t e : Prop) (h : territory «shmuel-(amora)» s t e) (x : e) : ¬t ∧ ¬s := by
  unfold territory at *
  grind

theorem limit (s e : Prop) : (territory «shmuel-(amora)» s True e ∨ territory «shmuel-(amora)» s False e) ↔ ¬(s ∧ e) := by
  unfold territory at *
  grind

end Talmud.LandShown
