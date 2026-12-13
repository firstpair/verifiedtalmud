import VerifiedTalmud.Catalog

namespace Talmud.PsalmBreak
open Catalog
set_option autoImplicit false

def lineEvidence (p : Person) (b s : Prop) := p=«rav» ∧ (b → s)

theorem separation (b s : Prop) (x : lineEvidence «rav» b s) (h : b) : s ∧ ¬ lineEvidence «rav» b (¬s) := by
  unfold lineEvidence at *
  grind

theorem converse (s : Prop) : lineEvidence «rav» False s ∧ (¬ lineEvidence «rav» True s ↔ ¬s) := by
  unfold lineEvidence at *
  grind

end Talmud.PsalmBreak
