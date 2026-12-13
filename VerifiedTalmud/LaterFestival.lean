import VerifiedTalmud.Catalog

namespace Talmud.LaterFestival
open Catalog

/- SOURCE: Rosh Hashanah 19a:5–7.
MODELING: Reconstruct the objection only. If abolition bars later additions, the dating argument excludes abolition. No actual dates assumed. -/

def coherent (p : Person) (ruin : Nat) (teacher : Nat) (event : Nat) (abolished : Prop) := p=«rav-tovi-b-matana» ∧ (ruin < teacher ∧ teacher ≤ event ∧ (abolished → event ≤ ruin))

theorem criterion (ruin : Nat) (teacher : Nat) (event : Nat) (abolished : Prop) (h : coherent «rav-tovi-b-matana» ruin teacher event abolished) : ruin < event ∧ ¬abolished := by
  unfold coherent at *
  grind

theorem consequence (ruin : Nat) (teacher : Nat) (event : Nat) (abolished : Prop) (h : ruin < teacher) : coherent «rav-tovi-b-matana» ruin teacher event abolished ↔ ¬abolished ∧ teacher ≤ event := by
  unfold coherent at *
  grind

end Talmud.LaterFestival
