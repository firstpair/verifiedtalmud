import VerifiedTalmud.Catalog
/-! 43b:6–7. Under the first explanation new eaters take priority over new foods. The coordinates record the two possible extensions. The Sages’ independent source for women remains a question in this paragraph. -/
namespace Talmud.ExtendingTheEatersOrTheFoods
open Catalog

def paragraph6 : List String := ["התם", "דליכא", "אוכלין", "מרבה", "נאכלין", "הכא", "דאיכא", "אוכלין", "לא", "שביק", "להו", "לאוכלין", "ומרבה", "נאכלין"]
def paragraph7 : List String := ["ורבנן", "דלית", "להו", "עירוב", "כל", "לא", "דרשי", "אלא", "נשים", "מנא", "להו"]

def words : List String := paragraph6 ++ paragraph7
abbrev extensionTargets (expound morePeople : Bool) := (expound && morePeople,expound && !morePeople)

theorem textualCase (p : Bool) :
    ((words.drop 0).take 5 = ["התם", "דליכא", "אוכלין", "מרבה", "נאכלין"] ∧
     (words.drop 5).take 9 = ["הכא", "דאיכא", "אוכלין", "לא", "שביק", "להו", "לאוכלין", "ומרבה", "נאכלין"]) ∧
    (extensionTargets true p = (false,true) ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 14).take 11 = ["ורבנן", "דלית", "להו", "עירוב", "כל", "לא", "דרשי", "אלא", "נשים", "מנא", "להו"]) ∧
    (extensionTargets false p = (false,false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ExtendingTheEatersOrTheFoods
