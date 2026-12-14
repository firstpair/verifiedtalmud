import VerifiedTalmud.Catalog
/-! 167b:11. The first flag marks two men named Yosef ben Shimon in one town. The second marks the presence of the other at the divorce. Without a namesake the rule imposes no condition in this model. -/
namespace Talmud.TwoYosefBenShimon
open Catalog

def words : List String := ["וליחוש", "לשני", "יוסף", "בן", "שמעון", "הדרים", "בעיר", "אחת", "דלמא", "כתיב", "גיטא", "ואזיל", "וממטי", "ליה", "לאיתתיה", "דהיאך", "אמר", "להו", "רב", "אחא", "בר", "הונא", "הכי", "אמר", "רב", "שני", "יוסף", "בן", "שמעון", "הדרים", "בעיר", "אחת", "אין", "מגרשין", "נשותיהן", "אלא", "זה", "בפני", "זה"]

abbrev mayDivorce (namesake present : Bool) := !namesake || present

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-huna» then decide ((words.drop 19).take 3 = ["אחא", "בר", "הונא"]) else
  if p = «rav» then decide ((words.drop 23).take 3 = ["אמר", "רב", "שני"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 32).take 7 = ["אין", "מגרשין", "נשותיהן", "אלא", "זה", "בפני", "זה"]) ∧
    (mayDivorce true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (n p : Bool) :
    (inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 7 = ["שני", "יוסף", "בן", "שמעון", "הדרים", "בעיר", "אחת"]) ∧
    (mayDivorce n p = false ↔ n = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases p <;> decide

end Talmud.TwoYosefBenShimon
