import VerifiedTalmud.Catalog
/-! 21b:12–13. Count the east, west, north and south winds as one each. The first flag marks the north wind rather than the south, the second marks wheat rather than olives. The table with its bread stood in the north and the lamp with its oil in the south. The mnemonic is given in the name of Rav Yosef, and some say Mar Zutra said it. -/
namespace Talmud.WindsForWheatAndOlives
open Catalog

def paragraph12 : List String := ["אמר", "מר", "כלפי", "מזרח", "הכל", "שמחין", "כלפי", "מערב", "הכל", "עצבין", "ורמינהו", "מזרחית", "לעולם", "יפה", "מערבית", "לעולם", "קשה", "רוח", "צפונית", "יפה", "לחטין", "בשעה", "שהביאו", "שליש", "וקשה", "לזיתים", "בזמן", "שהן", "חונטין", "רוח", "דרומית", "קשה", "לחטין", "בשעה", "שהביאו", "שליש", "ויפה", "לזיתים", "בזמן", "שהן", "חונטין"]
def paragraph13 : List String := ["ואמר", "רב", "יוסף", "ואיתימא", "מר", "זוטרא", "וסימניך", "שלחן", "בצפון", "ומנורה", "בדרום", "האי", "מרבה", "דידיה", "והאי", "מרבה", "דידיה"]

def words : List String := paragraph12 ++ paragraph13
abbrev good (northWind wheat : Bool) := northWind == wheat

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 42).take 3 = ["רב", "יוסף", "ואיתימא"]) else
  false

theorem textualCase (e w n s : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 6 = ["מזרחית", "לעולם", "יפה", "מערבית", "לעולם", "קשה"]) ∧
    (e = 1 → w = 1 → n = 1 → s = 1 → e + w + n + s = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n w : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 48).take 4 = ["שלחן", "בצפון", "ומנורה", "בדרום"]) ∧
    (good n w = true ↔ n = w) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases w <;> decide

end Talmud.WindsForWheatAndOlives
