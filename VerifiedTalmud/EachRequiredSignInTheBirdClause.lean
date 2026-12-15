import VerifiedTalmud.Catalog
/-! 29a:17. Each flag records satisfaction of the majority condition for one sign in the passage. Compare the two sufficiency tests while holding the two flags fixed. -/
namespace Talmud.EachRequiredSignInTheBirdClause
open Catalog

def words : List String := ["אלא", "מאי", "סיפא", "בקדשים", "רוב", "אחד", "בעוף", "הא", "איכא", "עולת", "העוף", "דבעי", "שני", "סימנין", "מאי", "רוב", "אחד", "רוב", "כל", "אחד", "ואחד", "ובדין", "הוא", "דליתני", "רוב", "שנים", "כיון", "דאיכא", "חטאת", "דסגי", "ליה", "בחד", "סימן", "מש\"ה", "לא", "פסיקא", "ליה"]

abbrev sufficient (burnt first second : Bool) := if burnt then first && second else first || second

theorem textualCase (a b : Bool) :
    ((words.drop 7).take 7 = ["הא", "איכא", "עולת", "העוף", "דבעי", "שני", "סימנין"] ∧
     (words.drop 14).take 7 = ["מאי", "רוב", "אחד", "רוב", "כל", "אחד", "ואחד"]) ∧
    (sufficient true a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 26).take 11 = ["כיון", "דאיכא", "חטאת", "דסגי", "ליה", "בחד", "סימן", "מש\"ה", "לא", "פסיקא", "ליה"]) ∧
    (sufficient true a b ≠ sufficient false a b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.EachRequiredSignInTheBirdClause
