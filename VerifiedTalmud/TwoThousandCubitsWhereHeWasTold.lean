import VerifiedTalmud.Catalog
/-! 44b:8–9. One who left his limit with permission and was told the matter was already done has two thousand cubits in every direction from where he stands; d is a distance he may walk. The first flag marks that he is still within his original limit, the second that he went out to rescue. Within his limit it is as if he never left; all who go out to rescue return to their places. -/
namespace Talmud.TwoThousandCubitsWhereHeWasTold
open Catalog

def paragraph8 : List String := ["מתני׳", "מי", "שיצא", "ברשות", "ואמרו", "לו", "כבר", "נעשה", "מעשה", "יש", "לו", "אלפים", "אמה", "לכל", "רוח"]
def paragraph9 : List String := ["אם", "היה", "בתוך", "התחום", "כאילו", "לא", "יצא", "כל", "היוצאים", "להציל", "חוזרין", "למקומן:"]

def words : List String := paragraph8 ++ paragraph9
abbrev limitCubits : Nat := 2000
abbrev returnsHome (withinLimit rescuer : Bool) : Bool := withinLimit || rescuer

theorem textualCase (d : Nat) :
    ((words.drop 9).take 6 = ["יש", "לו", "אלפים", "אמה", "לכל", "רוח"]) ∧
    (d ≤ limitCubits → d ≤ 2000) := by
  refine ⟨by decide, ?_⟩
  unfold limitCubits
  omega

theorem consequence (r w : Bool) :
    ((words.drop 22).take 4 = ["כל", "היוצאים", "להציל", "חוזרין"]) ∧
    (returnsHome true r = true ∧ returnsHome w true = true ∧ returnsHome false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases w <;> decide

end Talmud.TwoThousandCubitsWhereHeWasTold
