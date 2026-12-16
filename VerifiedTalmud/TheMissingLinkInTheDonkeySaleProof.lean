import VerifiedTalmud.Catalog
/-! 78b:1. The answer allows him to address another case. A fact about gear on the donkey then cannot be transferred by identity of cases. The model tracks only whether this particular transfer is supported. The original dispute remains open. -/
namespace Talmud.TheMissingLinkInTheDonkeySaleProof
open Catalog

def words : List String := ["מלתא", "אחריתי", "קאמר"]

abbrev transfer531 (sameCase loaded : Bool) := sameCase && loaded

theorem textualCase (l : Bool) :
    ((words.drop 0).take 3 = ["מלתא", "אחריתי", "קאמר"]) ∧
    (transfer531 false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s : Bool) :
    ((words.drop 0).take 3 = ["מלתא", "אחריתי", "קאמר"]) ∧
    (transfer531 s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheMissingLinkInTheDonkeySaleProof
