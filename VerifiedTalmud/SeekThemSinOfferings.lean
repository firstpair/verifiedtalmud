import VerifiedTalmud.Catalog
/-! 4a:7–12. Sin offerings. Novelty. -/
namespace Talmud.SeekThemSinOfferings
open Catalog

def paragraph7 : List String := ["ומן", "הכא", "נפקא", "ליה", "מהתם", "נפקא", "ליה", "(דברים", "כג:כב)", "כי", "דרוש", "ידרשנו", "אלו", "חטאות", "ואשמות"]
def paragraph8 : List String := ["מהו", "דתימא", "חידוש", "הוא", "שחידשה", "תורה", "בנזיר"]
def paragraph9 : List String := ["מאי", "חידוש", "אילימא", "דלא", "מתפיס", "ליה", "לחטאת", "נזיר", "בנדר", "הרי", "חטאת", "חלב", "שאין", "מתפיסה", "בנדר", "ועובר", "בבל", "תאחר"]
def paragraph10 : List String := ["אלא", "מאי", "חידושיה", "סד''א", "הואיל", "ואם", "אמר", "הריני", "נזיר", "אפילו", "מן", "חרצן", "הוי", "נזיר", "לכל", "אימא", "לא", "ליעבור", "עליה", "משום", "בל", "תאחר", "קמ''ל"]
def paragraph11 : List String := ["הניחא", "למ''ד", "כי", "נזיר", "מן", "חרצן", "הוי", "נזיר", "לכל", "אלא", "לר''ש", "דאמר", "אין", "נזיר", "עד", "שיזיר", "מכולן", "מאי", "איכא", "למימר", "ועוד", "האי", "חידוש", "לחומרא", "הוא"]
def paragraph12 : List String := ["אלא", "מאי", "חידושיה", "דסד''א", "הואיל"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev novelty5516 : Bool := true

theorem textualCase  :
    ((words.drop 9).take 6 = ["כי", "דרוש", "ידרשנו", "אלו", "חטאות", "ואשמות"]) ∧
    (novelty5516 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 5 = ["חידוש", "הוא", "שחידשה", "תורה", "בנזיר"]) ∧
    (novelty5516 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeekThemSinOfferings
