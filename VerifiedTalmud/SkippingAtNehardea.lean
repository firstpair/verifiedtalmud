import VerifiedTalmud.Catalog
/-! 55a:11. Yes. Yes. -/
namespace Talmud.SkippingAtNehardea
open Catalog

def words : List String := ["אתקין", "אמימר", "בנהרדעא", "דמדלגי", "דלוגי:"]

abbrev skip4539 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["אתקין"]) ∧
    (skip4539 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["דמדלגי", "דלוגי:"]) ∧
    (skip4539 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SkippingAtNehardea
