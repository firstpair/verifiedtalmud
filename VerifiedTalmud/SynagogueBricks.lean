import VerifiedTalmud.Catalog

namespace Talmud.SynagogueBricks
open Catalog
set_option autoImplicit false

def allowed (p : Person) (o t : Prop) := p=«rava» ∧ (t ∨ ¬o)

theorem history (t : Prop) : ¬(allowed «rava» True t ↔ allowed «rava» False t) ↔ ¬t := by
  unfold allowed at *
  grind

theorem recover (o t : Prop) (h : ¬allowed «rava» o t) : allowed «rava» o True ∧ allowed «rava» False t ∧ o ∧ ¬t := by
  unfold allowed at *
  grind

end Talmud.SynagogueBricks
