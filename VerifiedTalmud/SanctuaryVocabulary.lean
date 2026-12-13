import VerifiedTalmud.Catalog

namespace Talmud.SanctuaryVocabulary
open Catalog
set_option autoImplicit false

def coverage (a b x : Prop) := ((x → a) ∧ (¬x → b))

theorem uniform (a b : Prop) : (∀ x, coverage a b x) ↔ a ∧ b := by
  unfold coverage
  constructor
  · intro h
    have := h True
    have j := h False
    grind
  · grind

theorem asymmetric : coverage True False True ∧ ¬coverage True False False := by
  unfold coverage at *
  grind

end Talmud.SanctuaryVocabulary
