import VerifiedTalmud.Catalog
/-! 36a:7. The argument treats oil as the finished product. The two cases differ on the existence of a further improvement. The response challenges an analogy about blessings. It supplies a distinction without deciding the entire dispute. -/
namespace Talmud.TheNextStageAfterFlour
open Catalog

def words : List String := ["מי", "דמי", "התם", "לית", "ליה", "עלויא", "אחרינא", "הכא", "אית", "ליה", "עלויא", "אחרינא", "בפת"]

abbrev improvement569 (flour : Bool) : Option String := if flour then some "bread" else none

theorem textualCase  :
    ((words.drop 2).take 5 = ["התם", "לית", "ליה", "עלויא", "אחרינא"]) ∧
    (improvement569 false = none ∧ improvement569 true ≠ none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    ((words.drop 7).take 6 = ["הכא", "אית", "ליה", "עלויא", "אחרינא", "בפת"]) ∧
    (improvement569 f = some "bread" ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheNextStageAfterFlour
