import VerifiedTalmud.Catalog
/-! 104b:1. Yes. Deduction. -/
namespace Talmud.WritingForDeduction
open Catalog

def words : List String := ["אהני", "כתיבה", "לגירעון"]

abbrev effective4042 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["אהני", "כתיבה"]) ∧
    (effective4042 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["לגירעון"]) ∧
    (effective4042 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WritingForDeduction
