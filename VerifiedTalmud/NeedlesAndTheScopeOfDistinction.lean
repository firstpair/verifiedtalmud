import VerifiedTalmud.Catalog
/-! 52b:14. Keep the suggestion conditional on the accuracy of the recollection and restrict attention to the two domains discussed. The reply treats the needles alike for impurity. It does not specify a common purity value here. -/
namespace Talmud.NeedlesAndTheScopeOfDistinction
open Catalog

def words : List String := ["ועוד", "שאל", "שמעתי", "שחולקין", "בין", "מחט", "למחט", "אמר", "ליה", "שמא", "לא", "שמעת", "אלא", "לענין", "שבת", "דאי", "לענין", "טומאה", "דא", "ודא", "אחת", "היא"]

abbrev distinction65 (sabbath remembered : Bool) := sabbath && remembered

theorem textualCase (domain heard : Bool) :
    ((words.drop 2).take 5 = ["שמעתי", "שחולקין", "בין", "מחט", "למחט"] ∧
     (words.drop 9).take 6 = ["שמא", "לא", "שמעת", "אלא", "לענין", "שבת"]) ∧
    (distinction65 domain heard = true → domain = true ∧ heard = true) := by
  refine ⟨by decide, ?_⟩
  cases domain <;> cases heard <;> decide

theorem consequence (heard : Bool) :
    ((words.drop 15).take 7 = ["דאי", "לענין", "טומאה", "דא", "ודא", "אחת", "היא"]) ∧
    (distinction65 false heard = false ∧ distinction65 false heard = distinction65 false (!heard)) := by
  refine ⟨by decide, ?_⟩
  cases heard <;> decide

end Talmud.NeedlesAndTheScopeOfDistinction
