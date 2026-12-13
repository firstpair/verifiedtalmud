import VerifiedTalmud.Catalog

namespace Talmud.LeviteRequests
open Catalog
set_option autoImplicit false

def gain (p : Person) (f x : Prop) := p=«rabbi-akiva» ∧ f ∧ x ∨ p=«rabbi-yose-b-chalafta» ∧ f ∧ ¬x

theorem shared (f x : Prop) (h : gain «rabbi-akiva» f x ∨ gain «rabbi-yose-b-chalafta» f x) : f ∧ (x ↔ gain «rabbi-akiva» f x) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold gain at *
  grind

theorem alternatives (f : Prop) : (gain «rabbi-akiva» f True ∧ gain «rabbi-yose-b-chalafta» f False) ↔ f := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold gain at *
  grind

end Talmud.LeviteRequests
