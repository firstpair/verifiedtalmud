import VerifiedTalmud.Catalog
/-! 27a:7–8. Leah and Rachel label the two hypothetical sisters. Only the first act can exempt a rival under the proposed analysis. Allow the order of the two sisters to vary by relabeling. Test the proposed explanation of the plural. -/
namespace Talmud.OrderOfHalitzaWithTwoSisters
open Catalog

def paragraph7 : List String := ["אי", "הכי", "חלץ", "לאחיות", "אמאי", "לא", "נפטרו", "צרות", "בשלמא", "צרה", "דרחל", "לא", "תיפטר", "דכיון", "דחלץ", "לה", "ללאה", "והדר", "חלץ", "לרחל", "הויא", "לה", "חליצה", "דרחל", "חליצה", "פסולה", "אלא", "צרה", "דלאה", "תיפטר"]
def paragraph8 : List String := ["מאי", "לא", "נפטרו", "צרות", "נמי", "דקאמר", "אצרה", "דרחל", "והא", "צרות", "קאמר", "צרות", "דעלמא"]

def words : List String := paragraph7 ++ paragraph8
abbrev rivalReleased (firstLeah rivalOfLeah : Bool) := firstLeah == rivalOfLeah

theorem textualCase (l : Bool) :
    ((words.drop 13).take 7 = ["דכיון", "דחלץ", "לה", "ללאה", "והדר", "חלץ", "לרחל"] ∧
     (words.drop 26).take 4 = ["אלא", "צרה", "דלאה", "תיפטר"]) ∧
    (rivalReleased true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (first : Bool) :
    ((words.drop 36).take 7 = ["אצרה", "דרחל", "והא", "צרות", "קאמר", "צרות", "דעלמא"]) ∧
    (rivalReleased first true = !rivalReleased first false) := by
  refine ⟨by decide, ?_⟩
  cases first <;> decide

end Talmud.OrderOfHalitzaWithTwoSisters
