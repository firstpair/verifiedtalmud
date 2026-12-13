import VerifiedTalmud.Catalog

namespace Talmud.UnheardRuling
open Catalog
set_option autoImplicit false

def challenge (p : Person) (h d q : Prop) := p=«abaye» ∧ (h ∧ ¬d → ¬q)

theorem ignorance (h d q : Prop) (x : challenge «abaye» h d q) (y : q) : ¬h ∨ d := by
  unfold challenge at *
  grind

theorem contrast (h q : Prop) (y : q) : (challenge «abaye» h True q ∧ ¬challenge «abaye» h False q) ↔ h := by
  unfold challenge at *
  grind

end Talmud.UnheardRuling
