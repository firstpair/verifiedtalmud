import VerifiedTalmud.Catalog
/-! 105b:13–14. The flags mark a gift offered to the judge and its coming from a litigant before him. Though the shearing was a priest’s due, the man had a case, so Rabbi Yishmael disqualified himself and did not accept it. The flags mark a gift offered and a gift taken. He found himself arguing for the man though he took nothing, and what he would have taken was his own; all the more so for those who take bribes. -/
namespace Talmud.RabbiYishmaelAndTheFirstShearing
open Catalog

def paragraph13 : List String := ["ר'", "ישמעאל", "בר", "אלישע", "אייתי", "ליה", "ההוא", "גברא", "ראשית", "הגז", "אמר", "ליה", "מהיכא", "את", "א\"ל", "מדוך", "פלן", "ומהתם", "להכא", "לא", "הוה", "כהן", "למיתבא", "ליה", "א\"ל", "דינא", "אית", "לי", "ואמינא", "אגב", "אורחאי", "אייתי", "ליה", "למר", "א\"ל", "פסילנא", "לך", "לדינא", "לא", "קביל", "מיניה"]
def paragraph14 : List String := ["אותיב", "ליה", "זוגא", "דרבנן", "וקדייני", "ליה", "בהדי", "דקאזיל", "ואתי", "אמר", "אי", "בעי", "טעין", "הכי", "ואי", "בעי", "טעין", "הכי", "אמר", "תיפח", "נפשם", "של", "מקבלי", "שוחד", "ומה", "אני", "שלא", "נטלתי", "ואם", "נטלתי", "שלי", "נטלתי", "כך", "מקבלי", "שוחד", "על", "אחת", "כמה", "וכמה:"]

def words : List String := paragraph13 ++ paragraph14
abbrev disqualifiedJudge (offeredGift litigant : Bool) := offeredGift && litigant
abbrev biased (offered took : Bool) := offered || took

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 4 = ["ר'", "ישמעאל", "בר", "אלישע"]) else
  false

theorem textualCase (o l : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 35).take 6 = ["פסילנא", "לך", "לדינא", "לא", "קביל", "מיניה"]) ∧
    (disqualifiedJudge true true = true ∧ disqualifiedJudge false l = false ∧ disqualifiedJudge o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases l <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 65).take 8 = ["ומה", "אני", "שלא", "נטלתי", "ואם", "נטלתי", "שלי", "נטלתי"]) ∧
    (biased true false = true ∧ biased o true = true ∧ biased false false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RabbiYishmaelAndTheFirstShearing
