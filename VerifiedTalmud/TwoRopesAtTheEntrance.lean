import VerifiedTalmud.Catalog
/-! 112b:11. Two ties are specified. Leave the two numbered namesakes unresolved. Use the continuation on Shabbat 113a:1. In this model both ties must be temporary, even if opening just one allows passage. -/
namespace Talmud.TwoRopesAtTheEntrance
open Catalog

def words : List String := ["רבי", "אליעזר", "בן", "יעקב", "אומר", "קושרה", "כו':", "פשיטא", "לא", "צריכא", "דאית", "לה", "תרתי", "איסרי", "מהו", "דתימא"]

abbrev attribution := words.take 4
abbrev allowed (left right : Bool) := left && right

theorem textualCase  :
    ((words.drop 0).take 6 = ["רבי", "אליעזר", "בן", "יעקב", "אומר", "קושרה"] ∧
     (words.drop 10).take 4 = ["דאית", "לה", "תרתי", "איסרי"]) ∧
    (attribution = ["רבי","אליעזר","בן","יעקב"] ∧ words.length = 16) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 12).take 4 = ["תרתי", "איסרי", "מהו", "דתימא"]) ∧
    (allowed true true ≠ allowed true r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoRopesAtTheEntrance
