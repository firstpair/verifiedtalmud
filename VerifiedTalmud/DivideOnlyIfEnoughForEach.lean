import VerifiedTalmud.Catalog
/-! 11a:8–9. Enough for each. The flag says whether both want. -/
namespace Talmud.DivideOnlyIfEnoughForEach
open Catalog

def paragraph8 : List String := ["ולא", "את", "הטרקלין", "ולא", "את", "המורן", "ולא", "את", "השובך", "ולא", "את", "הטלית", "ולא", "את", "המרחץ", "ולא", "את", "בית", "הבד", "ולא", "את", "בית", "השלחין", "עד", "שיהא", "בהן", "כדי", "לזה", "וכדי", "לזה", "זה", "הכלל", "כל", "שיחלק", "ושמו", "עליו", "חולקין", "ואם", "לאו", "אין", "חולקין"]
def paragraph9 : List String := ["אימתי", "בזמן", "שאין", "שניהם", "רוצים", "אבל", "בזמן", "ששניהם", "רוצים", "אפי'", "פחות", "מכאן", "יחלוקו", "וכתבי", "הקדש", "אע\"פ", "ששניהם", "רוצים", "לא", "יחלוקו:"]

def words : List String := paragraph8 ++ paragraph9
abbrev divide4841 (bothWant : Bool) : Bool := bothWant

theorem textualCase  :
    ((words.drop 23).take 7 = ["עד", "שיהא", "בהן", "כדי", "לזה", "וכדי", "לזה"]) ∧
    (divide4841 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 46).take 8 = ["אבל", "בזמן", "ששניהם", "רוצים", "אפי'", "פחות", "מכאן", "יחלוקו"]) ∧
    (divide4841 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DivideOnlyIfEnoughForEach
