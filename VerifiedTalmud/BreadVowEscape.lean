import VerifiedTalmud.Catalog

namespace Talmud.BreadVowEscape
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 9:1:5.
MODELING: Use Pinhas's bread dilemma in the case where abstention means privation. Release removes the breach, without implying that the person eats. -/

def dilemma (p : Person) (eats : Prop) (released : Prop) (breaks : Prop) (hungry : Prop) := p=«rabbi-pinchas» ∧ (breaks ↔ eats ∧ ¬released) ∧ (hungry ↔ ¬eats)

theorem avoidingBothHarms (eats : Prop) (released : Prop) (breaks : Prop) (hungry : Prop) : dilemma «rabbi-pinchas» eats released breaks hungry → (¬breaks ∧ ¬hungry ↔ released ∧ eats) := by
  unfold dilemma at *
  grind

theorem noRelease (eats : Prop) (released : Prop) (breaks : Prop) (hungry : Prop) : dilemma «rabbi-pinchas» eats released breaks hungry → ¬released → (breaks ↔ ¬hungry) := by
  unfold dilemma at *
  grind

end Talmud.BreadVowEscape
