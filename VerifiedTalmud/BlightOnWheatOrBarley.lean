import VerifiedTalmud.Catalog
/-! 106a:1–2. Asked. Decree fulfilled. -/
namespace Talmud.BlightOnWheatOrBarley
open Catalog

def paragraph1 : List String := ["מאי", "זרע", "אחר", "מאי", "חיטי", "לגבי", "שעורים", "כזרע", "אחר", "דמי", "או", "לא", "כל", "העולם", "כולו", "בשדפון", "ושלו", "בירקון", "אי", "נמי", "כל", "העולם", "כולו", "בירקון", "ושלו", "בשדפון", "מאי", "תיקו"]
def paragraph2 : List String := ["אמר", "ליה", "זרעה", "חיטי", "ואזל", "הוא", "וזרעה", "שערי", "ואשתדוף", "רובא", "דבאגא", "ואשתדוף", "נמי", "הנך", "שערי", "דיליה", "מאי", "מי", "אמרינן", "דאמר", "ליה", "אילו", "זרעתה", "חיטי", "הוה", "נמי", "משתדפא", "או", "דלמא", "מצי", "אמר", "ליה", "אילו", "זרעתה", "חיטי", "הוה", "מקיים", "בי", "(איוב", "כב,", "כח)", "ותגזר", "אומר", "ויקם", "לך"]

def words : List String := paragraph1 ++ paragraph2
abbrev resolved4824 : Bool := false

theorem textualCase  :
    ((words.drop 4).take 8 = ["חיטי", "לגבי", "שעורים", "כזרע", "אחר", "דמי", "או", "לא"]) ∧
    (resolved4824 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 69).take 4 = ["ותגזר", "אומר", "ויקם", "לך"]) ∧
    (resolved4824 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlightOnWheatOrBarley
