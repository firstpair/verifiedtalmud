import VerifiedTalmud.Catalog

namespace Talmud.FourCubitExclusion
open Catalog

/- SOURCE: Zevachim 58b:7–11.
MODELING: Use the four distances from the alternative placements and the four separate one-cubit components. Test the proposed exclusion without assuming the alternatives exhaustive. -/

def alternatives (required : Nat) := required=27 ∨ required=22 ∨ required=11 ∨ required=6

def account (offset : Nat) := offset=1+1+1+1

theorem allAlternativesFail (required : Nat) (offset : Nat) : alternatives required → account offset → offset+2≤required := by
  unfold alternatives account at *
  grind

theorem firstAttainableCase (required : Nat) (offset : Nat) : alternatives required → account offset → (required≤offset+2 ↔ required=6) := by
  unfold alternatives account at *
  grind

end Talmud.FourCubitExclusion
