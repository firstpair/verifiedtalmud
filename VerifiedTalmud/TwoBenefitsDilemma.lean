import VerifiedTalmud.Catalog

namespace Talmud.TwoBenefitsDilemma
open Catalog
set_option autoImplicit false

def dilemma (p : Person) (w b g : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((w → b) ∧ (¬w → g))

theorem exhaustive (w b g : Prop) (x : dilemma «rabbi-yochanan-b-napacha» w b g) : (b ∨ g) ∧ (¬b → ¬w ∧ g) := by
  unfold dilemma at *
  grind

theorem unique (b g : Prop) : (dilemma «rabbi-yochanan-b-napacha» True b g ∧ ¬dilemma «rabbi-yochanan-b-napacha» False b g ↔ b ∧ ¬g) := by
  unfold dilemma at *
  grind

end Talmud.TwoBenefitsDilemma
