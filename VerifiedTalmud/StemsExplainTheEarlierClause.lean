import VerifiedTalmud.Catalog
/-! 39b:6. The later clause explains the earlier permission for stems in both states. Against the proposed unrestricted reading for leaves, the distinction matters precisely for dried leaves. -/
namespace Talmud.StemsExplainTheEarlierClause
open Catalog

def words : List String := ["והא", "מדקתני", "סיפא", "בקלח", "שלהן", "מכלל", "דרישא", "עלין", "פרושי", "קא", "מפרש", "כי", "קתני", "בין", "לחין", "בין", "יבשין", "אקלח"]

abbrev permitted198 (stem fresh : Bool) := stem || fresh

theorem textualCase (f : Bool) :
    ((words.drop 8).take 3 = ["פרושי", "קא", "מפרש"] ∧
     (words.drop 13).take 5 = ["בין", "לחין", "בין", "יבשין", "אקלח"]) ∧
    (permitted198 true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 5).take 3 = ["מכלל", "דרישא", "עלין"] ∧
     (words.drop 17).take 1 = ["אקלח"]) ∧
    (permitted198 false f ≠ true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.StemsExplainTheEarlierClause
