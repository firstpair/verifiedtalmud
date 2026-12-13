import VerifiedTalmud.Catalog

namespace Talmud.VowRecord
open Catalog
set_option autoImplicit false

def usable (p : Person) (h a : Prop) := p=«rabban-gamliel» ∧ (h ∧ a)

theorem distinction (h a : Prop) : (h ∧ ¬ usable «rabban-gamliel» h a) ↔ h ∧ ¬a := by
  unfold usable at *
  grind

theorem preservation (a : Prop) : (usable «rabban-gamliel» True a ↔ usable «rabban-gamliel» False a) ↔ ¬a := by
  unfold usable at *
  grind

end Talmud.VowRecord
