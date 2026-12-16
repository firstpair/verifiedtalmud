import VerifiedTalmud.Catalog
/-! 71a:1. The discussion begins on 70b. Slaughter on the fourteenth precedes the time of rejoicing and the animal was already dedicated to a different purpose. The pair records only these necessary conditions. The obligation to bring the Festival offering requires an unconsecrated source irrespective of the timing test. -/
namespace Talmud.TwoGroundsForRejectingTheEarlierOffering
open Catalog

def words : List String := ["בשעת", "שמחה", "וליכא", "משום", "חגיגה", "הוי", "דבר", "שבחובה", "וכל", "דבר", "שבחובה", "אינו", "בא", "אלא", "מן", "החולין"]

abbrev tests785 (festival previouslyConsecrated : Bool) := (festival, !previouslyConsecrated)

theorem textualCase  :
    ((words.drop 0).take 3 = ["בשעת", "שמחה", "וליכא"] ∧
     (words.drop 3).take 5 = ["משום", "חגיגה", "הוי", "דבר", "שבחובה"]) ∧
    (tests785 false true = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    ((words.drop 8).take 8 = ["וכל", "דבר", "שבחובה", "אינו", "בא", "אלא", "מן", "החולין"]) ∧
    ((tests785 f true).2 = false ∧ (tests785 f false).1 = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TwoGroundsForRejectingTheEarlierOffering
