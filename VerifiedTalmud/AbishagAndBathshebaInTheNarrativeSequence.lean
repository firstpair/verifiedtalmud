import VerifiedTalmud.Catalog
/-! 22a:13–14. The summons uses a prefixed preposition. Only the following verse and the report introduced by Yehuda contain the exact unprefixed two-word name. The first exact name ends before the report begins. The second occurrence lies after its five-word chain of attribution, inside the comment. -/
namespace Talmud.AbishagAndBathshebaInTheNarrativeSequence
open Catalog

def paragraph13 : List String := ["אבישג", "מאי", "היא", "דכתיב", "(מלכים", "א", "א,", "א)", "והמלך", "דוד", "זקן", "בא", "בימים", "וגו'", "ויאמרו", "לו", "עבדיו", "יבקשו", "וגו'", "וכתיב", "(מלכים", "א", "א,", "ג)", "ויבקשו", "נערה", "יפה", "וגו'", "וכתיב", "(מלכים", "א", "א,", "ד)", "והנערה", "יפה", "עד", "מאד", "ותהי", "למלך", "סוכנת", "ותשרתהו", "אמרה", "נינסבן", "אמר", "לה", "אסירת", "לי"]
def paragraph14 : List String := ["אמרה", "ליה", "חסריה", "לגנבא", "נפשיה", "לשלמא", "נקיט", "אמר", "להו", "קראו", "לי", "לבת", "שבע", "וכתיב", "(מלכים", "א", "א,", "טו)", "ותבא", "בת", "שבע", "אל", "המלך", "החדרה", "אמר", "רב", "יהודה", "אמר", "רב", "באותה", "שעה", "קינחה", "בת", "שבע", "בשלש", "עשרה", "מפות"]

def words : List String := paragraph13 ++ paragraph14
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 66).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «abishag» then decide ((words.drop 0).take 1 = ["אבישג"]) else
  if p = «king-david» then decide ((words.drop 9).take 1 = ["דוד"]) else
  if p = «batsheva3» then decide ((words.drop 66).take 2 = ["בת", "שבע"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 72).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 74).take 4 = ["אמר", "רב", "באותה", "שעה"]) else
  false

theorem textualCase  :
    (inPassage «abishag» = true ∧
     inPassage «king-david» = true ∧
     inPassage «batsheva3» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 3 = ["אבישג", "מאי", "היא"] ∧
     (words.drop 8).take 3 = ["והמלך", "דוד", "זקן"] ∧
     (words.drop 56).take 4 = ["קראו", "לי", "לבת", "שבע"] ∧
     (words.drop 65).take 3 = ["ותבא", "בת", "שבע"]) ∧
    (hits.length = 2 ∧ hits.headD 0 = 65 + 1 ∧ 58 < hits.headD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abishag» = true ∧
     inPassage «king-david» = true ∧
     inPassage «batsheva3» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 65).take 6 = ["ותבא", "בת", "שבע", "אל", "המלך", "החדרה"] ∧
     (words.drop 71).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"] ∧
     (words.drop 78).take 3 = ["קינחה", "בת", "שבע"]) ∧
    (hits.headD 0 + 2 < 71 ∧ 71 + 5 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbishagAndBathshebaInTheNarrativeSequence
