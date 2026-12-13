import VerifiedTalmud.Catalog

namespace Talmud.AttentionScope
open Catalog
set_option autoImplicit false

def reading (p : Person) (f o : Prop) := p=«rav-ashi» ∧ (f ∧ ¬o)

theorem opposition (f o : Prop) (h : reading «rav-ashi» f o) : ¬reading «rav-ashi» o f ∧ ¬(f ↔ o) := by
  unfold reading at *
  grind

theorem distinction : reading «rav-ashi» True False ∧ ¬reading «rav-ashi» False False ∧ ¬reading «rav-ashi» True True := by
  unfold reading at *
  grind

end Talmud.AttentionScope
