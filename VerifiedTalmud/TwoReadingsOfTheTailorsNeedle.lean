import VerifiedTalmud.Catalog
/-! 11b:5. On the proposed reading the Sabbath act is already restricted by decree. A precaution before nightfall would add a second layer. Holding the needle in the hand makes the underlying carrying ordinary. Even with the precaution fixed, the second layer depends on the disputed mode. -/
namespace Talmud.TwoReadingsOfTheTailorsNeedle
open Catalog

def words : List String := ["תנן", "לא", "יצא", "החייט", "במחטו", "סמוך", "לחשיכה", "שמא", "ישכח", "ויצא", "מאי", "לאו", "דתחובה", "לו", "בבגדו", "לא", "דנקיט", "ליה", "בידיה"]

abbrev additional235 (precaution unusual : Bool) := precaution && unusual

theorem textualCase (p : Bool) :
    ((words.drop 10).take 5 = ["מאי", "לאו", "דתחובה", "לו", "בבגדו"]) ∧
    (additional235 p true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (u : Bool) :
    ((words.drop 15).take 4 = ["לא", "דנקיט", "ליה", "בידיה"]) ∧
    (additional235 true u ≠ additional235 true false ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.TwoReadingsOfTheTailorsNeedle
