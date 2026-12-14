import VerifiedTalmud.Catalog
/-! 108a:1. The first flag marks something everyone recognizes, the second visible proof of permission. Baitos’s cakes are known to all, so no one suspects. The flags are as above. The belt shows that he owns a single shirt, so washing it raises no suspicion. -/
namespace Talmud.HisBeltIsProof
open Catalog

def words : List String := ["כל", "הסריקין", "אסורין", "וסריקי", "בייתוס", "מותרין", "התם", "הא", "אמר", "מר", "בר", "רב", "אשי", "איזורו", "מוכיח", "עליו:"]

abbrev noSuspicion (distinctive proofVisible : Bool) := distinctive || proofVisible

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 9).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 0).take 6 = ["כל", "הסריקין", "אסורין", "וסריקי", "בייתוס", "מותרין"]) ∧
    (noSuspicion true p = true ∧ noSuspicion false false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 13).take 3 = ["איזורו", "מוכיח", "עליו:"]) ∧
    (noSuspicion d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HisBeltIsProof
