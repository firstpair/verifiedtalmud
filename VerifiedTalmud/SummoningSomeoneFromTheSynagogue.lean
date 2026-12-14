import VerifiedTalmud.Catalog
/-! 28b:8. He recites a halakha. The model numbers the options: 1 halakha, 2 mishna, 3 a verse, 4 asking a child for his verse. He asks a child to recite his verse, or else lingers a little before leaving. -/
namespace Talmud.SummoningSomeoneFromTheSynagogue
open Catalog

def words : List String := ["א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "אי", "אצטריך", "ליה", "לאיניש", "למיקרי", "גברא", "מבי", "כנישתא", "מאי", "א\"ל", "אי", "צורבא", "מרבנן", "הוא", "לימא", "הלכתא", "ואי", "תנא", "הוא", "לימא", "מתני'", "ואי", "קרא", "הוא", "לימא", "פסוקא", "ואי", "לא", "לימא", "ליה", "לינוקא", "אימא", "לי", "פסוקיך", "א\"נ", "נישהי", "פורתא", "וניקום:"]

abbrev recitation (isScholar isTanna isReader : Bool) : Nat := if isScholar then 1 else if isTanna then 2 else if isReader then 3 else 4

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 2).take 3 = ["אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 6).take 1 = ["אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 17).take 6 = ["אי", "צורבא", "מרבנן", "הוא", "לימא", "הלכתא"]) ∧
    (recitation true false false = 1 ∧ recitation false true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 33).take 8 = ["ואי", "לא", "לימא", "ליה", "לינוקא", "אימא", "לי", "פסוקיך"]) ∧
    (recitation false false true = 3 ∧ recitation false false false = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SummoningSomeoneFromTheSynagogue
