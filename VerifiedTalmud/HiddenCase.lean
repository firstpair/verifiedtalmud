import VerifiedTalmud.Catalog

namespace Talmud.HiddenCase
open Catalog
set_option autoImplicit false

def dilemma (p : Person) (e w q : Prop) := p=«rami-b-hama» ∧ ((e → w) ∧ (w → ¬q))

theorem separate (e w q : Prop) (x : dilemma «rami-b-hama» e w q) (y : q) : ¬e ∧ ¬w := by
  unfold dilemma at *
  grind

theorem independent : dilemma «rami-b-hama» False False True ∧ dilemma «rami-b-hama» False False False := by
  unfold dilemma at *
  grind

end Talmud.HiddenCase
