import VerifiedTalmud.Catalog
/-! 28b:9. First exempt, last liable. Exempt then liable. -/
namespace Talmud.FirstClauseExemptLastLiable
open Catalog

def words : List String := ["ולטעמיך", "תיקשי", "לך", "היא", "גופא", "(קשיא)", "רישא", "פטור", "וסיפא", "חייב"]

abbrev clauses3318 : List Bool := [false,true]

theorem textualCase  :
    ((words.drop 0).take 5 = ["ולטעמיך", "תיקשי", "לך", "היא", "גופא"]) ∧
    (clauses3318.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["רישא", "פטור", "וסיפא", "חייב"]) ∧
    (clauses3318 = [false,true]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstClauseExemptLastLiable
