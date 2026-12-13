import VerifiedTalmud.Catalog

namespace Talmud.PriorExamination
open Catalog
set_option autoImplicit false

def inspect (p : Person) (i f t : Nat) := p=«rabbi-ammi» ∧ (i<f ∧ f≤t)

theorem separate (i f t : Nat) (h : inspect «rabbi-ammi» i f t) : i<t ∧ ¬inspect «rabbi-ammi» t f t ∧ f-i≥1 := by
  unfold inspect at *
  grind

theorem delay (i f t k : Nat) (h : inspect «rabbi-ammi» i f t) : (inspect «rabbi-ammi» (i+k) f t ↔ k<f-i) ∧ inspect «rabbi-ammi» i f (t+k) := by
  unfold inspect at *
  grind

end Talmud.PriorExamination
