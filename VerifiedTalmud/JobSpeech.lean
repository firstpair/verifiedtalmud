import VerifiedTalmud.Catalog

namespace Talmud.JobSpeech
open Catalog
set_option autoImplicit false

def reading (p : Person) (l h : Prop) := p=«rava» ∧ (¬l ∧ h)

theorem contrast (l h : Prop) (h₁ : reading «rava» l h) : ¬(¬l → ¬h) ∧ ¬(l ↔ h) := by
  unfold reading at *
  grind

theorem scope (l h : Prop) (k : reading «rava» l h) (s : Prop) (a : s → ¬l ∧ ¬h) : ¬s := by
  unfold reading at *
  grind

end Talmud.JobSpeech
