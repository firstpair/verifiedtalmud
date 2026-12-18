import VerifiedTalmud.Catalog
/-! 102a:20. The flags say whether it is within three handbreadths of the top and less than a handbreadth wide. Only in a further limited case. -/
namespace Talmud.WithinThreeOfTheTop
open Catalog

def words : List String := ["וכי", "אין", "בפחות", "משלשה", "סמוך", "לגג", "טפח", "נמי", "לא", "אמרן", "אלא", "שאין"]

abbrev lenient2516 (withinThree : Bool) (lessThanHandbreadth : Bool) : Bool := withinThree && lessThanHandbreadth

theorem textualCase  :
    ((words.drop 0).take 7 = ["וכי", "אין", "בפחות", "משלשה", "סמוך", "לגג", "טפח"]) ∧
    (lenient2516 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["נמי", "לא", "אמרן", "אלא", "שאין"]) ∧
    (lenient2516 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WithinThreeOfTheTop
