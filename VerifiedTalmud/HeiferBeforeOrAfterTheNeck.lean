import VerifiedTalmud.Catalog
/-! 25a:9–10. The first flag marks that the murderer was found, the second that its neck was already broken. Found before, it goes out to graze; after, it is buried. The first flag marks that its neck was broken, the second that the case was uncertain then. It came for an uncertainty, atoned for it, and is done. -/
namespace Talmud.HeiferBeforeOrAfterTheNeck
open Catalog

def paragraph9 : List String := ["תני", "עד", "שלא", "נראית", "לעריפה", "אימא", "סיפא", "משנערפה", "תקבר", "במקומה", "תני", "משנראית", "לעריפה"]
def paragraph10 : List String := ["אם", "כן", "אימא", "סיפא", "שעל", "הספק", "באה", "מתחלה", "כיפרה", "ספיקה", "והלכה", "לה", "ואי", "מחיים", "עדיין", "לא", "כיפרה", "ספיקתה"]

def words : List String := paragraph9 ++ paragraph10
abbrev released (murdererFound neckBroken : Bool) : Bool := murdererFound && !neckBroken
abbrev atoned (neckBroken uncertainThen : Bool) : Bool := neckBroken && uncertainThen

theorem textualCase (f n : Bool) :
    ((words.drop 0).take 5 = ["תני", "עד", "שלא", "נראית", "לעריפה"]) ∧
    (released f n = true ↔ f = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases n <;> decide

theorem consequence (n u : Bool) :
    ((words.drop 17).take 4 = ["שעל", "הספק", "באה", "מתחלה"]) ∧
    (atoned n u = true ↔ n = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases u <;> decide

end Talmud.HeiferBeforeOrAfterTheNeck
