import VerifiedTalmud.Catalog

namespace Talmud.UncertainCalfAward
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 5:1:1.
MODELING: Use the first case only. Cow and calf denote full separate damage amounts. Scale by four to avoid fractions, assuming exact divisibility for the chosen units. -/

def rule (cow : Nat) (calf : Nat) (award : Nat) := 4*award=2*cow+calf

theorem differenceFromHalf (cow : Nat) (calf : Nat) (award : Nat) : rule cow calf award → (2*award<cow+calf ↔ 0<calf) := by
  unfold rule at *
  grind

theorem equivalentMarginalChanges (cow : Nat) (calf : Nat) (award : Nat) : rule cow calf award → rule (cow+2) calf (award+1) ∧ rule cow (calf+4) (award+1) := by
  unfold rule at *
  grind

end Talmud.UncertainCalfAward
