import VerifiedTalmud.Catalog
/-! 88a:12. A true flag asks about fitness for the altar and a false flag about becoming liable to disqualification. The text gives two alternative attributions and does not choose. -/
namespace Talmud.SanctifyToDisqualify
open Catalog

def words : List String := ["אין", "כלי", "הלח", "מקדש", "[וכו']:", "אמר", "רב", "ואיתימא", "רב", "אסי", "אין", "מקדשין", "ליקרב", "אבל", "מקדשין", "ליפסל"]

abbrev sanctifies (toOffer : Bool) := !toOffer
abbrev candidates : List Person := [«rav», «rav-assi»]

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 2 = ["אמר", "רב"]) else
  if p = «rav-assi» then decide ((words.drop 9).take 1 = ["אסי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 10).take 6 = ["אין", "מקדשין", "ליקרב", "אבל", "מקדשין", "ליפסל"]) ∧
    (sanctifies o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 5).take 5 = ["אמר", "רב", "ואיתימא", "רב", "אסי"]) ∧
    (candidates.length = 2 ∧ candidates.head? ≠ candidates.getLast?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SanctifyToDisqualify
