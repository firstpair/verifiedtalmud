import VerifiedTalmud.Catalog

namespace Talmud.SharedCarry
open Catalog
set_option autoImplicit false

def halves (p : Person) (oneLapse oneDomain : Prop) :=
  oneLapse ∧ (p ≠ «rabbi-yose-b-chalafta» ∨ oneDomain)

theorem stricter (l d : Prop) :
    l ∧ ¬halves «rabbi-yose-b-chalafta» l d ↔ l ∧ ¬d := by
  unfold halves
  grind

theorem distinct_reasons (d : Prop) :
    (∀ l, halves «rabbi-yose-b-chalafta» l d ↔ l) ↔ d := by
  constructor
  · intro h
    have a := h True
    unfold halves at a
    grind
  · unfold halves
    grind

end Talmud.SharedCarry
