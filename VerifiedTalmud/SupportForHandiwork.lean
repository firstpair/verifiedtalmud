import VerifiedTalmud.Catalog
/-! 47b:4–5. For her handiwork. For the fruits. -/
namespace Talmud.SupportForHandiwork
open Catalog

def paragraph4 : List String := ["חייב", "במזונותיה", "וכו':", "תנו", "רבנן", "תיקנו", "מזונותיה", "תחת", "מעשה", "ידיה", "וקבורתה", "תחת", "כתובתה", "לפיכך", "בעל", "אוכל", "פירות"]
def paragraph5 : List String := ["פירות", "מאן", "דכר", "שמייהו", "חסורי", "מחסרא", "והכי", "קתני", "תיקנו", "מזונותיה", "תחת", "מעשה", "ידיה", "ופירקונה", "תחת", "פירות", "וקבורתה", "תחת", "כתובתה", "לפיכך", "בעל", "אוכל", "פירות"]

def words : List String := paragraph4 ++ paragraph5
abbrev fruits3990 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 5 = ["תיקנו", "מזונותיה", "תחת", "מעשה", "ידיה"]) ∧
    (fruits3990 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 3 = ["ופירקונה", "תחת", "פירות"]) ∧
    (fruits3990 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SupportForHandiwork
