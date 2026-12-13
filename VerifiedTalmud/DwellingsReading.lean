import VerifiedTalmud.Catalog

namespace Talmud.DwellingsReading
open Catalog
set_option autoImplicit false

def trigger (p : Person) (v s a : Prop) := p=«mar-ukva» ∧ ((v ∧ s) ∨ (¬v ∧ a))

theorem consensus (s a : Prop) : (trigger «mar-ukva» True s a ∧ trigger «mar-ukva» False s a) ↔ s ∧ a := by
  unfold trigger at *
  grind

theorem choice (s a : Prop) : (trigger «mar-ukva» True s a ↔ ¬trigger «mar-ukva» False s a) ↔ (s ↔ ¬a) := by
  unfold trigger at *
  grind

end Talmud.DwellingsReading
