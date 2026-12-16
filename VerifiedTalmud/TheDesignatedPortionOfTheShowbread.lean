import VerifiedTalmud.Catalog
/-! 8a:5–6. Before removal no particular handful has been identified, so the proposed constructive removal cannot follow from timing alone. For the showbread the frankincense is already identifiable. Its time for removal must also have arrived. -/
namespace Talmud.TheDesignatedPortionOfTheShowbread
open Catalog

def paragraph5 : List String := ["ואמאי", "תיהוי", "כמנחה", "שחסרה", "קודם", "קמיצה"]
def paragraph6 : List String := ["הא", "לא", "קשיא", "מנחה", "לא", "בריר", "ברירה", "קומץ", "דידיה", "והא", "בריר", "ברירה", "קומץ", "דידה", "וכיון", "שהגיע", "זמנה", "לפרק", "כמאן", "דפרקה", "דמיא"]

def words : List String := paragraph5 ++ paragraph6
abbrev detached261 (designated due : Bool) := designated && due

theorem textualCase (t : Bool) :
    ((words.drop 1).take 5 = ["תיהוי", "כמנחה", "שחסרה", "קודם", "קמיצה"] ∧
     (words.drop 9).take 6 = ["מנחה", "לא", "בריר", "ברירה", "קומץ", "דידיה"]) ∧
    (detached261 false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    ((words.drop 15).take 12 = ["והא", "בריר", "ברירה", "קומץ", "דידה", "וכיון", "שהגיע", "זמנה", "לפרק", "כמאן", "דפרקה", "דמיא"]) ∧
    (detached261 true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheDesignatedPortionOfTheShowbread
