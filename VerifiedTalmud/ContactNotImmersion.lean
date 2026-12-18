import VerifiedTalmud.Catalog
/-! 18a:3–5. The flag says whether he has other pure water. Without other water he is careful. -/
namespace Talmud.ContactNotImmersion
open Catalog

def paragraph3 : List String := ["ומי", "גזרינן", "והא", "תנן", "ושוין", "שמשיקין", "את", "המים", "בכלי", "אבן", "לטהרן", "אבל", "לא", "מטבילין", "ואי", "איתא", "נגזור", "השקה", "אטו", "הטבלה"]
def paragraph4 : List String := ["ותסברא", "אי", "אית", "ליה", "מים", "יפים", "הני", "למה", "לי", "למעבד", "להו", "השקה", "אלא", "דלית", "ליה", "וכיון", "דלית", "ליה", "מזהר", "זהיר", "בהו"]
def paragraph5 : List String := ["איתיביה", "מדלין", "בדלי", "טמא", "והוא", "טהור", "ואי", "איתא", "נגזור", "דלמא", "אתי", "לאטבוליה", "בעיניה", "שאני", "התם", "מתוך", "שלא", "הותרה", "לו", "אלא", "ע\"י", "דליו", "זכור", "הוא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev decree2306 (hasPureWater : Bool) := hasPureWater

theorem textualCase  :
    ((words.drop 4).take 7 = ["ושוין", "שמשיקין", "את", "המים", "בכלי", "אבן", "לטהרן"]) ∧
    (decree2306 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 9 = ["אלא", "דלית", "ליה", "וכיון", "דלית", "ליה", "מזהר", "זהיר", "בהו"]) ∧
    (decree2306 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ContactNotImmersion
