import VerifiedTalmud.Catalog

namespace Talmud.SatireException
open Catalog

/- SOURCE: Megillah 25b:17.
MODELING: Rav Nahman’s exception concerns the target of each mockery. A pair passes only when each passes. -/

def pair (p : Person) (firstIdol : Prop) (secondIdol : Prop) := p=«rav-nachman-b-yaakov» ∧ firstIdol ∧ secondIdol

theorem mixedTargets (firstIdol : Prop) (secondIdol : Prop) : (firstIdol ∨ secondIdol) ∧ ¬pair «rav-nachman-b-yaakov» firstIdol secondIdol ↔ (firstIdol ↔ ¬secondIdol) := by
  unfold pair at *
  grind

theorem orderIrrelevant (firstIdol : Prop) (secondIdol : Prop) : pair «rav-nachman-b-yaakov» firstIdol secondIdol ↔ pair «rav-nachman-b-yaakov» secondIdol firstIdol := by
  unfold pair at *
  grind

end Talmud.SatireException
