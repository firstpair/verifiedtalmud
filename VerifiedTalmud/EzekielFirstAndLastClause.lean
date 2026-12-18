import VerifiedTalmud.Catalog
/-! 78b:1. The flag says whether it is the first clause. The common priest; he answered yes. -/
namespace Talmud.EzekielFirstAndLastClause
open Catalog

def words : List String := ["האי", "קרא", "רישא", "בכהן", "גדול", "וסיפא", "בכהן", "הדיוט", "אמר", "ליה", "אין"]

abbrev clause2536 (first : Bool) : String := if first then "high priest" else "common priest"

theorem textualCase  :
    ((words.drop 0).take 5 = ["האי", "קרא", "רישא", "בכהן", "גדול"]) ∧
    (clause2536 true = "high priest") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 6 = ["וסיפא", "בכהן", "הדיוט", "אמר", "ליה", "אין"]) ∧
    (clause2536 false = "common priest") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EzekielFirstAndLastClause
