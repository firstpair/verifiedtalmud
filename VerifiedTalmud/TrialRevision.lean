import VerifiedTalmud.Catalog

namespace Talmud.TrialRevision
open Catalog
set_option autoImplicit false

def retry (p : Person) (a e : Prop) := p=«rabbi-yitzhak» ∧ (¬a ∨ e)

theorem exception (a : Prop) : (retry «rabbi-yitzhak» a True ∧ ¬retry «rabbi-yitzhak» a False) ↔ a := by
  unfold retry at *
  grind

theorem protection (e : Prop) : (retry «rabbi-yitzhak» False e ∧ ¬retry «rabbi-yitzhak» True e) ↔ ¬e := by
  unfold retry at *
  grind

end Talmud.TrialRevision
