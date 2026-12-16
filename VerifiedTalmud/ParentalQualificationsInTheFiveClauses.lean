import VerifiedTalmud.Catalog
/-! 71a:21. The repeated negative introduces five exclusions corresponding to grasping, bringing out, speaking, identifying and hearing. Each flag indicates all five conditions for one parent. Failure by either defeats this prerequisite for the classification. -/
namespace Talmud.ParentalQualificationsInTheFiveClauses
open Catalog

def words : List String := ["מתני׳", "היה", "אחד", "מהם", "גידם", "או", "חיגר", "או", "אלם", "או", "סומא", "או", "חרש", "אינו", "נעשה", "בן", "סורר", "ומורה", "שנאמר", "(דברים", "כא,", "יט)", "ותפשו", "בו", "אביו", "ואמו", "ולא", "גדמין", "והוציאו", "אותו", "ולא", "חגרין", "ואמרו", "ולא", "אלמין", "בננו", "זה", "ולא", "סומין", "איננו", "שומע", "בקולנו", "ולא", "חרשין"]

abbrev qualified157 (father mother : Bool) := father && mother

theorem textualCase  :
    ((words.drop 22).take 6 = ["ותפשו", "בו", "אביו", "ואמו", "ולא", "גדמין"] ∧
     (words.drop 39).take 5 = ["איננו", "שומע", "בקולנו", "ולא", "חרשין"]) ∧
    ((words.filter (· == "ולא")).length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f m : Bool) :
    ((words.drop 1).take 17 = ["היה", "אחד", "מהם", "גידם", "או", "חיגר", "או", "אלם", "או", "סומא", "או", "חרש", "אינו", "נעשה", "בן", "סורר", "ומורה"]) ∧
    (qualified157 f m = false ↔ m = false ∨ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.ParentalQualificationsInTheFiveClauses
