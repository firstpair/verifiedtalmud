import VerifiedTalmud.Catalog
/-! 98a:12–13. The preceding baraita generalizes permission for bones. Rava’s opening on this side supplies no details about the garment. Assume the two orders in Zevachim 98b:1–2. The lower layer is absorbed first. Vary whether the upper layer of sin-offering blood independently counts as touching the garment. -/
namespace Talmud.TheBoneAnalogyAndRavasNewQuestion
open Catalog

def paragraph12 : List String := ["אשם", "מה", "אשם", "עצמותיו", "מותרין", "אף", "כל", "עצמותיו", "מותרין"]
def paragraph13 : List String := ["אמר", "רבא", "פשיטא", "לי"]

def words : List String := paragraph12 ++ paragraph13
abbrev speaker := «rava»
abbrev laundering (sinBelow upperCounts : Bool) := sinBelow || upperCounts

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 10).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 1).take 8 = ["מה", "אשם", "עצמותיו", "מותרין", "אף", "כל", "עצמותיו", "מותרין"] ∧
     (words.drop 9).take 4 = ["אמר", "רבא", "פשיטא", "לי"]) ∧
    (speaker = «rava» ∧ paragraph12.count "עצמותיו" = 2 ∧ paragraph13 = ["אמר","רבא","פשיטא","לי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 4 = ["אמר", "רבא", "פשיטא", "לי"]) ∧
    (laundering s true ≠ laundering s false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheBoneAnalogyAndRavasNewQuestion
