import VerifiedTalmud.Catalog

namespace Talmud.MissingStars
open Catalog

/- SOURCE: Berakhot 59a:1–3.
MODELING: In the narrative two stars leave Pleiades and two from the Bear fill the opening. Count stars in the two groups after the transfer and before the promised restoration. -/

def transfer (pleiades : Nat) (bear : Nat) (finalP : Nat) (finalB : Nat) := 2≤pleiades ∧ finalP+2=pleiades+2 ∧ finalB+2=bear

theorem netLoss (pleiades : Nat) (bear : Nat) (finalP : Nat) (finalB : Nat) : transfer pleiades bear finalP finalB → finalP=pleiades ∧ finalP+finalB+2=pleiades+bear := by
  unfold transfer at *
  grind

theorem reversingTheTransfer (pleiades : Nat) (bear : Nat) (finalP : Nat) (finalB : Nat) : transfer pleiades bear finalP finalB → finalB+2=bear ∧ finalP-2+2=pleiades ∧ finalP-2<pleiades := by
  unfold transfer at *
  grind

end Talmud.MissingStars
