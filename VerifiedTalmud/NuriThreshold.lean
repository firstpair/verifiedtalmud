import VerifiedTalmud.Catalog

namespace Talmud.NuriThreshold
open Catalog

/- SOURCE: Ketubot 14b:12–13.
MODELING: Yohanan ben Nuri’s favorable majority criterion as challenged by Rava. Use a binary town population, without the next page’s response. -/

def nuriThreshold (p : Person) (eligible : Nat) (other : Nat) := p=«rabbi-yohanan-b-nuri» ∧ (other<eligible)

theorem criterion (eligible : Nat) (other : Nat) : nuriThreshold «rabbi-yohanan-b-nuri» eligible other ↔ eligible+other<2*eligible := by
  unfold nuriThreshold at *
  grind

theorem consequence (eligible : Nat) (other : Nat) : ¬nuriThreshold «rabbi-yohanan-b-nuri» eligible other ∧ nuriThreshold «rabbi-yohanan-b-nuri» (eligible+1) other ↔ eligible=other := by
  unfold nuriThreshold at *
  grind

end Talmud.NuriThreshold
