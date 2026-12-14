import VerifiedTalmud.Catalog
/-! 17b:13–15. The flags mark impurity of the inside and of the outside. For liquids made impure by a creeping animal, either surface carries the other. The question is whether Rabbi Yehuda retracted about foods as well. Rav Naḥman bar Yitzḥak’s proof begins after this point. -/
namespace Talmud.YehudaRetractionScope
open Catalog

def paragraph13 : List String := ["אי", "הכי", "אדתני", "במה", "דברים", "אמורים", "שנטמאו", "מחמת", "משקין", "ליפלוג", "וליתני", "בדידה", "במה", "דברים", "אמורים", "במשקין", "הבאין", "מחמת", "ידים", "אבל", "במשקין", "הבאין", "מחמת", "שרץ", "נטמא", "תוכו", "נטמא", "גבו", "נטמא", "גבו", "נטמא", "תוכו", "אלא", "מחוורתא", "כדשנין", "מעיקרא", "חזר", "בו", "רבי", "יהודה"]
def paragraph14 : List String := ["איבעיא", "להו", "מכלים", "הוא", "דהדר", "ביה", "אבל", "באוכלין", "כרבי", "יוסי", "ורבי", "שמעון", "סבירא", "ליה", "או", "דילמא", "לגמרי", "הדר", "ביה", "כרבי", "מאיר"]
def paragraph15 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "תא", "שמע", "פרה", "ששתתה", "מי", "חטאת", "בשרה", "טמא", "רבי", "יהודה", "אומר"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev wholeImpure (inner outer : Bool) := inner || outer
abbrev fullRetraction (vessels foods : Bool) := vessels && foods

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 36).take 4 = ["חזר", "בו", "רבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 49).take 1 = ["יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 51).take 1 = ["שמעון"]) else
  if p = «rabbi-meir» then decide ((words.drop 60).take 1 = ["מאיר"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 63).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (i o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 24).take 8 = ["נטמא", "תוכו", "נטמא", "גבו", "נטמא", "גבו", "נטמא", "תוכו"]) ∧
    (wholeImpure i o = wholeImpure o i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 46).take 8 = ["אבל", "באוכלין", "כרבי", "יוסי", "ורבי", "שמעון", "סבירא", "ליה"] ∧
     (words.drop 54).take 7 = ["או", "דילמא", "לגמרי", "הדר", "ביה", "כרבי", "מאיר"]) ∧
    (fullRetraction true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.YehudaRetractionScope
