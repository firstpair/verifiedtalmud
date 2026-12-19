import VerifiedTalmud.Catalog
/-! 5b:15–16. If you rebel. It was hidden. -/
namespace Talmud.HiddenAnointingOil
open Catalog

def paragraph15 : List String := ["דאמר", "לו", "יה", "יצדיק", "עליך", "את", "הדין", "אם", "תמרוד", "בי", "שנאמר", "(דברי", "הימים", "ב", "לו,", "י)", "ויביאהו", "בבלה", "וכתיב", "(דברי", "הימים", "ב", "לו,", "יג)", "וגם", "במלך", "נבוכדנאצר", "מלך", "בבל", "מרד", "אשר", "השביעו", "באלהים"]
def paragraph16 : List String := ["ומי", "הוה", "שמן", "המשחה", "והתניא", "משנגנז", "ארון", "נגנז", "צנצנת", "המן", "וצלוחית", "שמן", "המשחה", "ומקלו", "של", "אהרן", "שקדים", "ופרחים"]

def words : List String := paragraph15 ++ paragraph16
abbrev hidden3487 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 3 = ["אם", "תמרוד", "בי"]) ∧
    (hidden3487 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 4 = ["ומי", "הוה", "שמן", "המשחה"]) ∧
    (hidden3487 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HiddenAnointingOil
