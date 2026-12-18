import VerifiedTalmud.Catalog
/-! 35a:5. The flag says whether the case is monetary. The Gemara asks for the source. -/
namespace Talmud.MonetaryCasesSameDay
open Catalog

def words : List String := ["דיני", "ממונות", "גומרין", "בו", "ביום", "כו':", "מנהני", "מילי"]

abbrev sameDay2776 (monetary : Bool) : Bool := monetary

theorem textualCase  :
    ((words.drop 0).take 5 = ["דיני", "ממונות", "גומרין", "בו", "ביום"]) ∧
    (sameDay2776 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 2 = ["מנהני", "מילי"]) ∧
    (sameDay2776 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MonetaryCasesSameDay
