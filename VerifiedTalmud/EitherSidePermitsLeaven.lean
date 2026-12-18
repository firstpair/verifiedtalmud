import VerifiedTalmud.Catalog
/-! 87a:12. The flag says whether he disagrees with the court. Also leaven on Passover. -/
namespace Talmud.EitherSidePermitsLeaven
open Catalog

def words : List String := ["דאי", "להאי", "גיסא", "קא", "שרי", "חמץ", "בפסח", "ואי", "להאי", "גיסא", "קא", "שרי", "חמץ", "בפסח"]

abbrev karet3365 (disagrees : Bool) : Bool := disagrees

theorem textualCase  :
    ((words.drop 0).take 7 = ["דאי", "להאי", "גיסא", "קא", "שרי", "חמץ", "בפסח"]) ∧
    (karet3365 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 7 = ["ואי", "להאי", "גיסא", "קא", "שרי", "חמץ", "בפסח"]) ∧
    (karet3365 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EitherSidePermitsLeaven
