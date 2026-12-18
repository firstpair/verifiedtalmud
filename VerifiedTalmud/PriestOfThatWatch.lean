import VerifiedTalmud.Catalog
/-! 109b:6–7. The flag says whether any priest may take it. He may not keep it. -/
namespace Talmud.PriestOfThatWatch
open Catalog

def paragraph6 : List String := ["תנו", "רבנן", "(במדבר", "ה,", "ח)", "לה'", "לכהן", "קנאו", "השם", "ונתנו", "לכהן", "שבאותו", "משמר", "אתה", "אומר", "לכהן", "שבאותו", "משמר", "או", "אינו", "אלא", "לכל", "כהן", "שירצה", "כשהוא", "אומר", "(במדבר", "ה,", "ח)", "מלבד", "איל", "הכפורים", "אשר", "יכפר", "בו", "עליו", "הרי", "לכהן", "שבאותו", "משמר", "הכתוב", "מדבר"]
def paragraph7 : List String := ["ת\"ר", "הרי", "שהיה", "גוזל", "כהן", "מנין", "שלא", "יאמר", "הואיל", "ויוצא", "לכהנים", "והרי", "הוא", "תחת", "ידי", "יהא", "שלי", "ודין", "הוא", "אי", "בשל", "אחרים", "הוא", "זוכה", "בשל", "עצמו", "לא", "כ\"ש"]

def words : List String := paragraph6 ++ paragraph7
abbrev recipient3168 (anyPriest : Bool) : Bool := !anyPriest

theorem textualCase  :
    ((words.drop 7).take 6 = ["קנאו", "השם", "ונתנו", "לכהן", "שבאותו", "משמר"]) ∧
    (recipient3168 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 43).take 16 = ["הרי", "שהיה", "גוזל", "כהן", "מנין", "שלא", "יאמר", "הואיל", "ויוצא", "לכהנים", "והרי", "הוא", "תחת", "ידי", "יהא", "שלי"]) ∧
    (recipient3168 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestOfThatWatch
