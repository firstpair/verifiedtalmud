import VerifiedTalmud.Catalog

namespace Talmud.FluentAmidah
open Catalog
set_option autoImplicit false

def form (p : Person) (f a : Prop) := p=«rabban-gamliel» ∧ a ∨ p=«rabbi-akiva» ∧ (a ↔ f)

theorem gamliel (f a : Prop) (x : form «rabbi-akiva» f a) : (form «rabban-gamliel» f a ↔ f) := by
  have distinct : «rabban-gamliel» ≠ «rabbi-akiva» := by decide
  unfold form at *
  grind

theorem change (a b : Prop) (x : form «rabbi-akiva» False a) (y : form «rabbi-akiva» True b) : ¬a ∧ b ∧ ¬form «rabban-gamliel» False a := by
  have distinct : «rabban-gamliel» ≠ «rabbi-akiva» := by decide
  unfold form at *
  grind

end Talmud.FluentAmidah
