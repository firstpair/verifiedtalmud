import VerifiedTalmud.Catalog
/-! 28a:5. For distinct claimants take the possibility the text offers, a sale between production and loss. Require both transfer and the fall after that transfer for this particular reconstruction. Score the two claims by the later possession they establish. Where witnesses to the fall are present, adding evidence about weaving leaves the choice unchanged. -/
namespace Talmud.WeavingAndTheLaterLoss
open Catalog

def words : List String := ["עדי", "אריגה", "ועדי", "נפילה", "תנתן", "לעדי", "נפילה", "דאמרינן", "זבוני", "זבנה", "ומאיניש", "אחרינא", "נפל"]

def fits (sale lossLater : Bool) := sale && lossLater
def strongest (weave fall : Bool) : Nat :=
  if fall then 2 else if weave then 1 else 0

theorem textualCase (transfer later : Bool) :
    ((words.drop 0).take 4 = ["עדי", "אריגה", "ועדי", "נפילה"] ∧
     (words.drop 7).take 6 = ["דאמרינן", "זבוני", "זבנה", "ומאיניש", "אחרינא", "נפל"]) ∧
    (fits true true = true ∧ (fits transfer later = false ↔ transfer = false ∨ later = false)) := by
  refine ⟨by decide, ?_⟩
  cases transfer <;> cases later <;> decide

theorem consequence (fall : Bool) :
    ((words.drop 4).take 3 = ["תנתן", "לעדי", "נפילה"]) ∧
    ((strongest true fall = strongest false fall ↔ fall = true) ∧ strongest true true = 2) := by
  refine ⟨by decide, ?_⟩
  cases fall <;> decide

end Talmud.WeavingAndTheLaterLoss
