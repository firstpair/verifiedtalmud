import VerifiedTalmud.Catalog
/-! 6b:4. The flag says whether it concerns banners. For the honor of the banners. -/
namespace Talmud.BannersAndInheritance
open Catalog

def words : List String := ["ולא", "והא", "חלוקין", "בדגלים", "כנחלתן", "כך", "חנייתן", "כדי", "לחלק", "כבוד", "לדגלים"]

abbrev separate2955 (banners : Bool) : Bool := banners

theorem textualCase  :
    ((words.drop 0).take 4 = ["ולא", "והא", "חלוקין", "בדגלים"]) ∧
    (separate2955 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 7 = ["כנחלתן", "כך", "חנייתן", "כדי", "לחלק", "כבוד", "לדגלים"]) ∧
    (separate2955 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BannersAndInheritance
