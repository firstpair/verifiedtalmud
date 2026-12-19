import VerifiedTalmud.Catalog
/-! 2b:14. Says. Your field no mixtures. -/
namespace Talmud.YourFieldMixtures
open Catalog

def words : List String := ["תלמוד", "לומר", "כלאים", "שדך", "לא"]

abbrev forbidden4946 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["תלמוד", "לומר"]) ∧
    (forbidden4946 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["כלאים", "שדך", "לא"]) ∧
    (forbidden4946 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YourFieldMixtures
