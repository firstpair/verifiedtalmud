import VerifiedTalmud.Catalog

namespace Talmud.LampImpurity
open Catalog
set_option autoImplicit false

def proofBasis (p : Person) (d l : Prop) := p=«rava» ∧ d ∧ ¬l

theorem necessity (d l : Prop) (a : d) : ¬proofBasis «rava» d l ↔ l := by
  unfold proofBasis at *
  grind

theorem contrast (d l : Prop) (h : proofBasis «rava» d l) : d ∧ ¬proofBasis «rava» d True ∧ ¬proofBasis «rava» False l := by
  unfold proofBasis at *
  grind

end Talmud.LampImpurity
