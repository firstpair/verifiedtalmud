import VerifiedTalmud.Catalog
/-! 71a:1. Yes. So. -/
namespace Talmud.ReverseTheReading
open Catalog

def words : List String := ["איפכא", "מתנינן", "לה:"]

abbrev reversed5335 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["איפכא"]) ∧
    (reversed5335 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["מתנינן", "לה:"]) ∧
    (reversed5335 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReverseTheReading
