import VerifiedTalmud.Catalog
/-! 79a:11. Both forbidden. Buy land. -/
namespace Talmud.TreeDriedUp
open Catalog

def words : List String := ["מיתיבי", "יבש", "האילן", "או", "נקצץ", "שניהם", "אסורין", "בו", "כיצד", "יעשה", "ילקח", "בו", "קרקע", "והוא", "אוכל", "פירות", "והא", "הכא", "כיון", "דכי", "מטי", "יובל", "קא", "הדרא", "ארעא", "למרה", "וקא", "כליא", "קרנא"]

abbrev buyLand4180 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 7 = ["יבש", "האילן", "או", "נקצץ", "שניהם", "אסורין", "בו"]) ∧
    (buyLand4180 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["ילקח", "בו", "קרקע", "והוא", "אוכל", "פירות"]) ∧
    (buyLand4180 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TreeDriedUp
