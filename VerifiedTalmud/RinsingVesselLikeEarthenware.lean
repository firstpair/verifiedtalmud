import VerifiedTalmud.Catalog
/-! 38a:6–7. No inside. The flag says whether inside impure; back too. -/
namespace Talmud.RinsingVesselLikeEarthenware
open Catalog

def paragraph6 : List String := ["למה", "לי", "למיתלייה", "בכלי", "חרס", "נימא", "כל", "שאין", "לו", "תוך", "בכלי", "שטף", "אין", "לו", "אחורים", "לחליקה"]
def paragraph7 : List String := ["הא", "קמ\"ל", "דיש", "לו", "תוך", "הרי", "הוא", "ככלי", "חרס", "מה", "כלי", "חרס", "נטמא", "תוכו", "נטמא", "גבו", "לא", "נטמא", "תוכו", "לא", "נטמא", "גבו", "אף", "כלי", "שטף", "נטמא", "תוכו", "נטמא", "גבו", "לא", "נטמא", "תוכו", "לא", "נטמא", "גבו"]

def words : List String := paragraph6 ++ paragraph7
abbrev back3940 (inside : Bool) : Bool := inside

theorem textualCase  :
    ((words.drop 5).take 7 = ["נימא", "כל", "שאין", "לו", "תוך", "בכלי", "שטף"]) ∧
    (back3940 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 4 = ["נטמא", "תוכו", "נטמא", "גבו"]) ∧
    (back3940 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RinsingVesselLikeEarthenware
