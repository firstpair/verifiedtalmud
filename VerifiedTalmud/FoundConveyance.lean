import VerifiedTalmud.Catalog

namespace Talmud.FoundConveyance
open Catalog

/- SOURCE: Bava Metzia 14a:2–4.
MODELING: Test the baraita’s challenge to Shmuel’s proposed return of a found deed. Assume the comparison to a deed of conveyance and the extension from admitted to denied debt only conditionally. -/

def foundConveyance (p : Person) (both : Prop) (withhold : Prop) (extrapolate : Prop) := p=«shmuel-(amora)» ∧ ((both → withhold) ∧ (¬both ∧ extrapolate → withhold))

theorem criterion (both : Prop) (withhold : Prop) (extrapolate : Prop) (h : foundConveyance «shmuel-(amora)» both withhold extrapolate) (e : extrapolate) : withhold := by
  unfold foundConveyance at *
  grind

theorem consequence (both : Prop) (extrapolate : Prop) : foundConveyance «shmuel-(amora)» both False extrapolate ↔ ¬both ∧ ¬extrapolate := by
  unfold foundConveyance at *
  grind

end Talmud.FoundConveyance
