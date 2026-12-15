import VerifiedTalmud.Catalog
/-! 70a:11–12. The flags mark that the rights go to two residents and that they go to one. Two may renounce in favor of two. Same flags. To one, no. -/
namespace Talmud.TwoRenounceOnlyToTwo
open Catalog

def paragraph11 : List String := ["מידי", "איריא", "הא", "כדאיתא", "והא", "כדאיתא"]
def paragraph12 : List String := ["תדע", "דקתני", "סיפא", "דרישא", "ושנים", "שלא", "עירבו", "נותנין", "רשותן", "לשנים", "שעירבו", "לשנים", "אין", "לאחד", "לא"]

def words : List String := paragraph11 ++ paragraph12
abbrev renounceAllowed (toTwo toOne : Bool) : Bool := toTwo && !toOne

theorem textualCase (t : Bool) :
    ((words.drop 10).take 7 = ["ושנים", "שלא", "עירבו", "נותנין", "רשותן", "לשנים", "שעירבו"]) ∧
    (renounceAllowed t false = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    ((words.drop 17).take 4 = ["לשנים", "אין", "לאחד", "לא"]) ∧
    (renounceAllowed t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoRenounceOnlyToTwo
