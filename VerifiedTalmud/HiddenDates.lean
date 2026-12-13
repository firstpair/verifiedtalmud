import VerifiedTalmud.Catalog

namespace Talmud.HiddenDates
open Catalog
set_option autoImplicit false

def support (p : Person) (b t : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (b ∧ (b ∨ t))

theorem thorn (b t : Prop) : ((b ∨ t) ∧ ¬ support «rabban-shimon-b-gamliel-(ii)» b t) ↔ t ∧ ¬b := by
  unfold support at *
  grind

theorem loss (b t : Prop) : (support «rabban-shimon-b-gamliel-(ii)» b t ↔ support «rabban-shimon-b-gamliel-(ii)» b False) ∧ ¬ support «rabban-shimon-b-gamliel-(ii)» False t := by
  unfold support at *
  grind

end Talmud.HiddenDates
