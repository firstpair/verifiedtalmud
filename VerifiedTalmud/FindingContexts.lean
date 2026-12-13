import VerifiedTalmud.Catalog

namespace Talmud.FindingContexts
open Catalog
set_option autoImplicit false

def finding (p : Person) (l a : Prop) := p=«rava» ∧ ((l ↔ ¬a))

theorem inversion (l a : Prop) (h : finding «rava» l a) : ¬finding «rava» (¬l) a ∧ finding «rava» (¬l) (¬a) := by
  unfold finding at *
  grind

theorem uniform (a : Prop) : ¬(finding «rava» True a ∧ finding «rava» False a) ∧ (finding «rava» True a ∨ finding «rava» False a) := by
  unfold finding at *
  grind

end Talmud.FindingContexts
