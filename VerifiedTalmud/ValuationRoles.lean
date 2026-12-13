import VerifiedTalmud.Catalog

namespace Talmud.ValuationRoles
open Catalog

/- SOURCE: Arakhin 13b:20–21.
MODELING: Meir distinguishes the person assessed from the maker of the valuation vow. Each variable denotes eligibility for the role. -/

def distinction (p : Person) (vows : Prop) (valued : Prop) := p=«rabbi-meir» ∧ valued ∧ ¬vows

theorem roleReversal (vows : Prop) (valued : Prop) : distinction «rabbi-meir» vows valued ↔ ¬(valued → vows) := by
  unfold distinction at *
  grind

theorem noBlanketExclusion (vows : Prop) (valued : Prop) : distinction «rabbi-meir» vows valued → ¬vows ∧ ¬(¬vows → ¬valued) := by
  unfold distinction at *
  grind

end Talmud.ValuationRoles
