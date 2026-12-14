import VerifiedTalmud.Catalog

namespace Talmud.ServiceExtensionClause
open Catalog
set_option autoImplicit false

def required (e s : Prop) := (e ∨ s)

theorem novel (e : Prop) : (required e True ∧ ¬required e False) ↔ ¬e := by
  unfold required at *
  grind

theorem unchanged (e s : Prop) : (required e s ↔ required e False) ↔ (s → e) := by
  unfold required at *
  grind

end Talmud.ServiceExtensionClause
