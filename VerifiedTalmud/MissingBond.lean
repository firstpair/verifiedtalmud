import VerifiedTalmud.Catalog

namespace Talmud.MissingBond
open Catalog

/- SOURCE: Yevamot 18a:7–9.
MODELING: The proposed reading of Meir allows a precaution against losing the levirate obligation to explain the prohibition without assuming a substantial bond. -/

def missingBond (p : Person) (bond : Prop) (risk : Prop) (guard : Prop) := p=«rabbi-meir» ∧ (bond ∨ (risk ∧ guard))

theorem criterion (risk : Prop) (guard : Prop) : missingBond «rabbi-meir» False risk guard ↔ risk ∧ guard := by
  unfold missingBond at *
  grind

theorem consequence (risk : Prop) (guard : Prop) : missingBond «rabbi-meir» False risk guard ∧ missingBond «rabbi-meir» True risk guard ↔ risk ∧ guard := by
  unfold missingBond at *
  grind

end Talmud.MissingBond
