import VerifiedTalmud.Catalog

namespace Talmud.DestructionMethodDistinction
open Catalog
set_option autoImplicit false

def burn (p : Person) (c f : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (c ∨ f)

theorem override (c f : Prop) : (burn «rabbi-yehudah-b-ilai» c f ∧ ¬f) ↔ c ∧ ¬f := by
  unfold burn at *
  grind

theorem ordinary (f : Prop) : (burn «rabbi-yehudah-b-ilai» False f ↔ f) ∧ burn «rabbi-yehudah-b-ilai» True f := by
  unfold burn at *
  grind

end Talmud.DestructionMethodDistinction
