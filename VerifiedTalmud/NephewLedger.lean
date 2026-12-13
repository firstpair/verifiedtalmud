import VerifiedTalmud.Catalog

namespace Talmud.NephewLedger
open Catalog

/- SOURCE: Bava Batra 10a:7.
MODELING: Track only the earmarked seven hundred in Yohanan ben Zakkai’s dream narrative. The remaining seventeen are later taken. No general prediction assumed. -/

def record (p : Person) (donated : Nat) (left : Nat) (collected : Nat) := p=«rabban-yochanan-b-zakkai» ∧ donated+left=700 ∧ left=17 ∧ collected=left

theorem charityBalance (donated : Nat) (left : Nat) (collected : Nat) : record «rabban-yochanan-b-zakkai» donated left collected → donated=683 := by
  unfold record at *
  grind

theorem totalLoss (donated : Nat) (left : Nat) (collected : Nat) : record «rabban-yochanan-b-zakkai» donated left collected → donated+collected=700 ∧ donated+left+collected>700 := by
  unfold record at *
  grind

end Talmud.NephewLedger
