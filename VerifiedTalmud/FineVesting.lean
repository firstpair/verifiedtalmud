import VerifiedTalmud.Catalog

namespace Talmud.FineVesting
open Catalog

/- SOURCE: Ketubot 42b:8–10.
MODELING: Yosef’s solution limits the special collection prerequisite to the specified fine. Compare the ordinary vesting rule for others with judgment no later than collection. -/

def different (p : Person) (judgment : Nat) (collect : Nat) (death : Nat) := p=«rav-yosef-b-chiyya» ∧ (judgment<death ∧ death≤collect)

theorem criterion (judgment : Nat) (collect : Nat) (death : Nat) (h : different «rav-yosef-b-chiyya» judgment collect death) : judgment<collect := by
  unfold different at *
  grind

theorem consequence (judgment : Nat) (collect : Nat) (death : Nat) (h : collect=judgment+1) : different «rav-yosef-b-chiyya» judgment collect death ↔ death=collect := by
  unfold different at *
  grind

end Talmud.FineVesting
