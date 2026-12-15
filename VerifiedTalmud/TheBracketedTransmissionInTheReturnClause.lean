import VerifiedTalmud.Catalog
/-! 45a:9. Read the bracketed version with the aligned edition as Rav Yehuda reporting Rav. The brackets are part of the supplied text. Remove the bracketed three tokens for comparison only. The first word of the reported clause remains unchanged. -/
namespace Talmud.TheBracketedTransmissionInTheReturnClause
open Catalog

def words : List String := ["אמר", "רב", "[יהודה", "אמר", "רב]", "שחוזרין", "בכלי", "זיין", "למקומן", "כדתניא", "בראשונה", "היו", "מניחין", "כלי", "זיינן", "בבית", "הסמוך", "לחומה"]

abbrev chain := [«rav-yehudah-b-yechezkel»,«rav»]
abbrev introduction := words.take 5
abbrev shorter := introduction.take 2
abbrev bodyOfReport := words.drop 5

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "[יהודה"]) else
  if p = «rav» then decide ((words.drop 4).take 1 = ["רב]"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "[יהודה", "אמר", "רב]"]) ∧
    (chain.Nodup ∧ chain.head? = some «rav-yehudah-b-yechezkel» ∧ chain.getLast? = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 6 = ["אמר", "רב", "[יהודה", "אמר", "רב]", "שחוזרין"]) ∧
    (shorter = ["אמר","רב"] ∧ (shorter ++ bodyOfReport)[2]? = some "שחוזרין" ∧ words[5]? = bodyOfReport.head?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheBracketedTransmissionInTheReturnClause
