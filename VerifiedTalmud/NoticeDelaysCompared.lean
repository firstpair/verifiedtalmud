import VerifiedTalmud.Catalog

namespace Talmud.NoticeDelaysCompared
open Catalog

/- SOURCE: Bava Kamma 112b:15–17.
MODELING: For the ordinary case corrected in the Gemara, index the Tuesday dispatch, Wednesday return and Thursday appearance on successive days. Do not generalize the exceptional twelve-month delay. -/

def ordinary (sent : Nat) (returned : Nat) (hearing : Nat) := returned=sent+1 ∧ hearing=returned+1

theorem twoIntervals (sent : Nat) (returned : Nat) (hearing : Nat) : ordinary sent returned hearing → hearing-sent=2 ∧ returned<hearing := by
  unfold ordinary at *
  grind

theorem noSpareDay (sent : Nat) (returned : Nat) (hearing : Nat) : ordinary sent returned hearing → ∀ d, returned<d → hearing≤d := by
  unfold ordinary at *
  grind

end Talmud.NoticeDelaysCompared
