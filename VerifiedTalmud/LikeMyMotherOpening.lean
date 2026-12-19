import VerifiedTalmud.Catalog
/-! 14a:4–7. Vowed item. Said nothing. -/
namespace Talmud.LikeMyMotherOpening
open Catalog

def paragraph4 : List String := ["ומי", "איכא", "לאסוקי", "על", "דעתא", "הכי", "הא", "מדקתני", "סיפא", "האומר", "לאשתו", "הרי", "את", "עלי", "כאימא", "פותחין", "לו", "פתח", "ממקום", "אחר", "מכלל", "דרישא", "לא", "בעיא", "שאלה", "אלא", "מחוורתא", "חולין", "ממילא", "נסבה"]
def paragraph5 : List String := ["מנא", "הני", "מילי", "אמר", "קרא", "איש", "כי", "ידור", "נדר", "לה'", "עד", "שידור", "בדבר", "הנדור"]
def paragraph6 : List String := ["אי", "הכי", "אפילו", "בדבר", "האסור", "נמי", "דהא", "כתיב", "לאסור", "איסר", "על", "נפשו", "לאסור", "איסר", "מבעי", "ליה", "לכדתניא", "איזהו", "איסר", "האמור", "בתורה", "וכו':"]
def paragraph7 : List String := ["האומר", "לאשתו", "הרי", "את", "עלי", "כאימא", "וכו':", "ורמינהו", "הרי", "את", "עלי", "כבשר", "אימא", "כבשר", "אחותי", "כערלה", "וככלאי", "הכרם", "לא", "אמר", "כלום"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev nothing5286 : Bool := true

theorem textualCase  :
    ((words.drop 40).take 4 = ["עד", "שידור", "בדבר", "הנדור"]) ∧
    (nothing5286 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 74).take 5 = ["הרי", "את", "עלי", "כבשר", "אימא"]) ∧
    (nothing5286 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LikeMyMotherOpening
