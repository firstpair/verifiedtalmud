import VerifiedTalmud.Catalog

namespace Talmud.RedemptionSuccessors
open Catalog
set_option autoImplicit false

def clauses (a b s : Prop) := ((¬a → s) ∧ (¬b → s))

theorem coverage (a b s : Prop) (x : clauses a b s) (y : ¬s) : a ∧ b := by
  unfold clauses at *
  grind

theorem simultaneous : clauses True True True ∧ clauses True True False := by
  unfold clauses at *
  grind

end Talmud.RedemptionSuccessors
