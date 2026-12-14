import VerifiedTalmud.Catalog

namespace Talmud.NeutralOutcome
open Catalog
set_option autoImplicit false

def reading (p : Person) (g b c r : Prop) := p=«rabbi-hanina-b-gamliel» ∧ ((b ↔ g) ∧ ¬(b ∧ c) ∧ (r → ¬g → c))

theorem omission (g : Prop) (h : ¬g) : reading «rabbi-hanina-b-gamliel» g False False False ∧ reading «rabbi-hanina-b-gamliel» g False True False ∧ ¬(reading «rabbi-hanina-b-gamliel» g False False True) := by
  unfold reading at *
  grind

theorem sufficient (g b c : Prop) (x : reading «rabbi-hanina-b-gamliel» g b c False) : (reading «rabbi-hanina-b-gamliel» g b c True ↔ b ∨ c) ∧ (c → ¬g) := by
  unfold reading at *
  grind

end Talmud.NeutralOutcome
