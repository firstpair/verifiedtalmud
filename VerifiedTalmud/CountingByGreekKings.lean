import VerifiedTalmud.Catalog
/-! 10a:4. He was being deflected; the flag says whether in exile. In exile one counts by Greek kings. -/
namespace Talmud.CountingByGreekKings
open Catalog

def words : List String := ["הוא", "סבר", "דחויי", "קא", "מדחי", "ליה", "נפק", "דק", "ואשכח", "דתניא", "בגולה", "אין", "מונין", "אלא", "למלכי", "יונים", "בלבד"]

abbrev era2904 (exile : Bool) : String := if exile then "Greek kings" else "other"

theorem textualCase  :
    ((words.drop 0).take 6 = ["הוא", "סבר", "דחויי", "קא", "מדחי", "ליה"]) ∧
    (era2904 true = "Greek kings") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 7 = ["בגולה", "אין", "מונין", "אלא", "למלכי", "יונים", "בלבד"]) ∧
    (era2904 true = "Greek kings") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountingByGreekKings
