import VerifiedTalmud.Catalog

namespace Talmud.DepositOrGuarantee
open Catalog
set_option autoImplicit false

def guarantor (p : Person) (g s d : Prop) := p=«rabbi-yitzhak» ∧ ((s → g) ∧ (g → d))

theorem included (g s d : Prop) (x : guarantor «rabbi-yitzhak» g s d) (k : s) : g ∧ d := by
  unfold guarantor at *
  grind

theorem converse (s : Prop) : (guarantor «rabbi-yitzhak» False s True ↔ ¬s) ∧ guarantor «rabbi-yitzhak» True s True := by
  unfold guarantor at *
  grind

end Talmud.DepositOrGuarantee
