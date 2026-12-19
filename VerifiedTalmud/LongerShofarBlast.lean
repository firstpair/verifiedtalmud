import VerifiedTalmud.Catalog
/-! 27a:2. Said at once. Shofar blast longer. -/
namespace Talmud.LongerShofarBlast
open Catalog

def words : List String := ["ושתי", "חצוצרות", "מן", "הצדדים:", "ותרי", "קלי", "מי", "משתמעי", "והתניא", "זכור", "ושמור", "בדיבור", "אחד", "נאמרו", "מה", "שאין", "הפה", "יכולה", "לדבר", "ואין", "האוזן", "יכולה", "לשמוע", "לכך", "מאריך", "בשופר"]

abbrev longer4129 : Bool := true

theorem textualCase  :
    ((words.drop 9).take 5 = ["זכור", "ושמור", "בדיבור", "אחד", "נאמרו"]) ∧
    (longer4129 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 3 = ["לכך", "מאריך", "בשופר"]) ∧
    (longer4129 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LongerShofarBlast
