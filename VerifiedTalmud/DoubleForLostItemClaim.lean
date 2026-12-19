import VerifiedTalmud.Catalog
/-! 63b:1. Double payment. For every lost thing. -/
namespace Talmud.DoubleForLostItemClaim
open Catalog

def words : List String := ["באבידה", "משלם", "תשלומי", "כפל", "שנאמר", "(שמות", "כב,", "ח)", "על", "כל", "אבידה", "אשר", "יאמר"]

abbrev factor3481 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 4 = ["באבידה", "משלם", "תשלומי", "כפל"]) ∧
    (factor3481 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["על", "כל", "אבידה", "אשר", "יאמר"]) ∧
    (factor3481 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoubleForLostItemClaim
