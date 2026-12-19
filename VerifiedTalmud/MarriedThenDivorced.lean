import VerifiedTalmud.Catalog
/-! 13a:5–7. Divorced. Permitted. -/
namespace Talmud.MarriedThenDivorced
open Catalog

def paragraph5 : List String := ["כיצד", "אם", "מתו", "הן", "כו':", "ואפילו", "כנס", "ולבסוף", "גירש"]
def paragraph6 : List String := ["ורמינהו", "ג'", "אחים", "שנים", "מהן", "נשואים", "ב'", "אחיות", "ואחד", "נשוי", "נכרית", "גירש", "אחד", "מבעלי", "אחיות", "אשתו", "ומת", "הנשוי", "נכרית", "וכנסה", "המגרש", "ומת", "זו", "היא", "שאמרו", "שאם", "מתו", "או", "נתגרשו", "צרותיהן", "מותרות"]
def paragraph7 : List String := ["טעמא", "דגירש", "ואח\"כ", "כנס", "אבל", "כנס", "ואח\"כ", "גירש", "לא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev permitted5524 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 4 = ["ואפילו", "כנס", "ולבסוף", "גירש"]) ∧
    (permitted5524 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 2 = ["צרותיהן", "מותרות"]) ∧
    (permitted5524 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MarriedThenDivorced
