import VerifiedTalmud.Catalog
/-! 89b:18. Each proposed source independently supports the stated rabbinic derivation. Model support from the cited paths alone. Failure of support leaves the conclusion undecided. -/
namespace Talmud.TwoSourcesForIncitementAnalogy
open Catalog

def words : List String := ["מדיחי", "עיר", "הנדחת", "בסקילה", "מ\"ט", "דרבנן", "גמרי", "הדחה", "הדחה", "או", "ממסית", "או", "מנביא", "שהדיח"]

abbrev supported (lay prophet : Bool) := lay || prophet

theorem textualCase (p : Bool) :
    ((words.drop 6).take 8 = ["גמרי", "הדחה", "הדחה", "או", "ממסית", "או", "מנביא", "שהדיח"]) ∧
    (supported true p = true ∧ supported p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (l p : Bool) :
    ((words.drop 0).take 4 = ["מדיחי", "עיר", "הנדחת", "בסקילה"] ∧
     (words.drop 9).take 5 = ["או", "ממסית", "או", "מנביא", "שהדיח"]) ∧
    (supported l p = false ↔ l = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

end Talmud.TwoSourcesForIncitementAnalogy
