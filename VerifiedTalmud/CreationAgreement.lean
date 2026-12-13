import VerifiedTalmud.Catalog

namespace Talmud.CreationAgreement
open Catalog
set_option autoImplicit false

def reading (p : Person) (u a b : Prop) := p=«rabbi-simlai» ∧ ((u → a) ∧ (u → b))

theorem singular (u a b : Prop) (x : reading «rabbi-simlai» u a b) (h : ¬a ∨ ¬b) : ¬u := by
  unfold reading at *
  grind

theorem independent (a b : Prop) : (reading «rabbi-simlai» True a b ↔ a ∧ b) ∧ reading «rabbi-simlai» False a b := by
  unfold reading at *
  grind

end Talmud.CreationAgreement
