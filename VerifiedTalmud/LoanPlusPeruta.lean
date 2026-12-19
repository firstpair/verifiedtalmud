import VerifiedTalmud.Catalog
/-! 48b:3. Not betrothed. Peruta. -/
namespace Talmud.LoanPlusPeruta
open Catalog

def words : List String := ["ואי", "בעית", "אימא", "דכ\"ע", "אין", "אומן", "קונה", "בשבח", "כלי", "וישנה", "לשכירות", "מתחלה", "ועד", "סוף", "ומקדש", "במלוה", "אינה", "מקודשת", "והכא", "במאי", "עסקינן", "כגון", "שהוסיף", "לה", "נופך", "משלו", "דמר", "סבר", "מלוה", "ופרוטה", "דעתיה", "אפרוטה", "ומר", "סבר", "דעתיה", "אמלוה"]

abbrev mindOnPeruta5166 : Bool := true

theorem textualCase  :
    ((words.drop 14).take 4 = ["ומקדש", "במלוה", "אינה", "מקודשת"]) ∧
    (mindOnPeruta5166 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 6 = ["דמר", "סבר", "מלוה", "ופרוטה", "דעתיה", "אפרוטה"]) ∧
    (mindOnPeruta5166 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LoanPlusPeruta
