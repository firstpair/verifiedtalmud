import VerifiedTalmud.Catalog
/-! 13b:2–3. The flag records such an offer. Rabban Shimon ben Gamliel has two catalog entries and is not linked. On the emended baraita the first view also heeds a demand to buy or sell, and the dissenting view heeds neither. -/
namespace Talmud.TakeTheFullMeasure
open Catalog

def paragraph2 : List String := ["ת\"ש", "כל", "שאילו", "יחלק", "ושמו", "עליו", "חולקין", "אם", "לאו", "מעלין", "אותו", "בדמים", "תנאי", "היא", "דתניא", "טול", "אתה", "שיעור", "ואני", "פחות", "שומעין", "לו", "רבן", "שמעון", "בן", "גמליאל", "אומר", "אין", "שומעין", "לו"]
def paragraph3 : List String := ["היכי", "דמי", "אילימא", "כדתני", "מאי", "טעמא", "דרשב\"ג", "אלא", "לאו", "חסורי", "מחסרא", "והכי", "קאמר", "טול", "אתה", "שיעור", "ואני", "פחות", "שומעין", "לו", "וגוד", "או", "אגוד", "נמי", "שומעין", "לו", "ואתא", "רשב\"ג", "למימר", "אין", "שומעין", "לו"]

def words : List String := paragraph2 ++ paragraph3
abbrev firstView (offer : Bool) := offer
abbrev gamlielView (_offer : Bool) := false

theorem textualCase (o : Bool) :
    ((words.drop 15).take 7 = ["טול", "אתה", "שיעור", "ואני", "פחות", "שומעין", "לו"]) ∧
    (firstView o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    ((words.drop 50).take 6 = ["וגוד", "או", "אגוד", "נמי", "שומעין", "לו"]) ∧
    (firstView o ≠ gamlielView o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TakeTheFullMeasure
