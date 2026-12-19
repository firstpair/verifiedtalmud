import VerifiedTalmud.Catalog
/-! 89a:8. Log. Yes. -/
namespace Talmud.MeasuredByLog
open Catalog

def words : List String := ["בלוג", "היה", "מודד:"]

abbrev measure5050 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["בלוג"]) ∧
    (measure5050 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["היה", "מודד:"]) ∧
    (measure5050 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeasuredByLog
