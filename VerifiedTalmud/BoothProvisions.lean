import VerifiedTalmud.Catalog

namespace Talmud.BoothProvisions
open Catalog

/- SOURCE: Yoma 67a:5–6.
MODELING: In the report associated with Meir, model one escort party and one offer per booth with the last escort falling short. The report of non-use concerns need, here taken as no requests. -/

def record (p : Person) (booths : Nat) (offers : Nat) (used : Nat) (escorts : Nat) := p=«rabbi-meir» ∧ offers=booths ∧ used=0 ∧ escorts+1=booths

theorem distinctCounts (booths : Nat) (offers : Nat) (used : Nat) (escorts : Nat) : record «rabbi-meir» booths offers used escorts → offers-used=escorts+1 ∧ 0<offers := by
  unfold record at *
  grind

theorem aLoneBooth (booths : Nat) (offers : Nat) (used : Nat) (escorts : Nat) : record «rabbi-meir» booths offers used escorts → (escorts=0 ↔ booths=1 ∧ offers=1 ∧ used=0) := by
  unfold record at *
  grind

end Talmud.BoothProvisions
