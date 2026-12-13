import VerifiedTalmud.Catalog

namespace Talmud.ConjugalTerms
open Catalog
set_option autoImplicit false

def remedy (p : Person) (i d k : Prop) := p=«rav-huna» ∧ (i → d ∧ k)

theorem unmet (i d k : Prop) (h : remedy «rav-huna» i d k) (e : i) (s : ¬d ∨ ¬k) : False := by
  unfold remedy at *
  grind

theorem nonunique : remedy «rav-huna» False True True ∧ remedy «rav-huna» False False False := by
  unfold remedy at *
  grind

end Talmud.ConjugalTerms
