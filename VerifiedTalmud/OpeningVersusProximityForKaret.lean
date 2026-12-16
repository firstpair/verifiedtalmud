import VerifiedTalmud.Catalog
/-! 28a:18. The opening of the verse favors intent beyond the time limit for the penalty. The objection appeals to the nearer antecedent. These two textual criteria alone leave the penalty disputed. -/
namespace Talmud.OpeningVersusProximityForKaret
open Catalog

def words : List String := ["ואימא", "והנפש", "האוכלת", "ממנו", "זהו", "חוץ", "למקומו", "ולמעוטי", "חוץ", "לזמנו", "מסתברא", "חוץ", "לזמנו", "עדיף", "דפתח", "ביה", "אדרבה", "חוץ", "למקומו", "עדיף", "דסמיך", "ליה"]

abbrev selectTime349 (opening : Bool) := if opening then words[12]? else words[18]?

theorem textualCase  :
    ((words.drop 10).take 6 = ["מסתברא", "חוץ", "לזמנו", "עדיף", "דפתח", "ביה"]) ∧
    (selectTime349 true = some "לזמנו") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 6 = ["אדרבה", "חוץ", "למקומו", "עדיף", "דסמיך", "ליה"]) ∧
    (selectTime349 false = some "למקומו" ∧ selectTime349 true ≠ selectTime349 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OpeningVersusProximityForKaret
