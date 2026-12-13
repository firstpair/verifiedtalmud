import VerifiedTalmud.Catalog

namespace Talmud.MidpointUncertainty
open Catalog

/- SOURCE: Kiddushin 30a:13.
MODELING: Yosef’s verse objection. Classify by which side of the marker has more verses, leaving ties separate. Splitting an earlier verse into three adds two to the preceding count. -/

def firstHalf (p : Person) (beforeCount : Nat) (afterCount : Nat) := p=«rav-yosef-b-chiyya» ∧ beforeCount<afterCount

theorem reversalWindow (beforeCount : Nat) (afterCount : Nat) : firstHalf «rav-yosef-b-chiyya» beforeCount afterCount → (¬firstHalf «rav-yosef-b-chiyya» (beforeCount+2) afterCount ↔ afterCount-beforeCount≤2) := by
  unfold firstHalf at *
  grind

theorem strictReversal (beforeCount : Nat) (afterCount : Nat) : firstHalf «rav-yosef-b-chiyya» beforeCount afterCount ∧ afterCount<beforeCount+2 ↔ afterCount=beforeCount+1 := by
  unfold firstHalf at *
  grind

end Talmud.MidpointUncertainty
