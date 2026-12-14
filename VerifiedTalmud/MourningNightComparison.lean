import VerifiedTalmud.Catalog

namespace Talmud.MourningNightComparison
open Catalog
set_option autoImplicit false

def reading (p : Person) (d : Nat) (t e : Prop) := p=«rav-mari» ∧ ((d=13 ∨ d=14) ∧ (t ↔ d=14) ∧ (e ↔ ¬t))

theorem not_parallel (d f : Nat) (t u : Prop) (x : reading «rav-mari» d t True) (y : reading «rav-mari» f u False) : d<f ∧ (u ∧ ¬t) := by
  unfold reading at *
  grind

theorem comparison (d f : Nat) (t u e g : Prop) (x : reading «rav-mari» d t e) (y : reading «rav-mari» f u g) : ((e ↔ g) ↔ d=f) ∧ ((e ↔ g) ↔ (t ↔ u)) := by
  unfold reading at *
  grind

end Talmud.MourningNightComparison
