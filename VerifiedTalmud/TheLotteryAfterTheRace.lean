import VerifiedTalmud.Catalog
/-! 28a:9. Compare a resolved priority order with the later lottery. The reported tie motivates the change and is outside the resolved-order comparison. Hold selection by the lottery fixed and vary only arrival priority. -/
namespace Talmud.TheLotteryAfterTheRace
open Catalog

def words : List String := ["מעשה", "ב'", "היו", "שוין", "רצין", "עולין", "בכבש", "ודחף", "אחד", "מהם", "את", "חבירו", "ונשברה", "רגלו", "וכשראו", "בית", "דין", "שהיו", "באים", "לידי", "סכנה", "התקינו", "שלא", "יהו", "תורמין", "את", "המזבח", "אלא", "בפייס"]

abbrev admitted (reform first winner : Bool) := if reform then winner else first

theorem textualCase (f w : Bool) :
    ((words.drop 0).take 7 = ["מעשה", "ב'", "היו", "שוין", "רצין", "עולין", "בכבש"] ∧
     (words.drop 21).take 8 = ["התקינו", "שלא", "יהו", "תורמין", "את", "המזבח", "אלא", "בפייס"]) ∧
    (admitted false f w ≠ admitted true f w ↔ f ≠ w) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

theorem consequence (w : Bool) :
    ((words.drop 21).take 8 = ["התקינו", "שלא", "יהו", "תורמין", "את", "המזבח", "אלא", "בפייס"]) ∧
    (admitted true true w = admitted true false w ∧ (admitted true true w = true ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheLotteryAfterTheRace
