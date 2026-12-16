import VerifiedTalmud.Catalog
/-! 18b:11. A listener learns of it, dies and passes the news on. This is offered as a possibility. The same observation fits direct awareness and a report by a newcomer. -/
namespace Talmud.TheSpiritsCouldHaveBeenTold
open Catalog

def words : List String := ["דילמא", "איניש", "אחרינא", "שכיב", "ואזיל", "ואמר", "להו"]

abbrev informed564 (direct heard died told : Bool) := direct || (heard && died && told)

theorem textualCase (h d t : Bool) :
    ((words.drop 0).take 7 = ["דילמא", "איניש", "אחרינא", "שכיב", "ואזיל", "ואמר", "להו"]) ∧
    (informed564 false h d t = true ↔ h = true ∧ d = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> cases t <;> decide

theorem consequence  :
    ((words.drop 0).take 7 = ["דילמא", "איניש", "אחרינא", "שכיב", "ואזיל", "ואמר", "להו"]) ∧
    (informed564 true false false false = informed564 false true true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSpiritsCouldHaveBeenTold
