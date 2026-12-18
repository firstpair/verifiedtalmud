import VerifiedTalmud.Catalog
/-! 81a:1. The flag says whether a suitor wishes to marry her. A second man. -/
namespace Talmud.RightDueToASecond
open Catalog

def words : List String := ["זכות", "הראויה", "לשני:"]

abbrev protected3247 (suitor : Bool) : Bool := suitor

theorem textualCase  :
    ((words.drop 0).take 1 = ["זכות"]) ∧
    (protected3247 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["הראויה", "לשני:"]) ∧
    (protected3247 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RightDueToASecond
