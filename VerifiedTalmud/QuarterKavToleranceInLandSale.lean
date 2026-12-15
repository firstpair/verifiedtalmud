import VerifiedTalmud.Catalog
/-! 95a:1. For a sale allowing slight variation, measure excess in eighths of a kav per beit se’a. Two eighths are within tolerance. The aligned explanation requires return of the entire excess, including the portion otherwise tolerated. -/
namespace Talmud.QuarterKavToleranceInLandSale
open Catalog

def words : List String := ["התם", "הן", "חסר", "הן", "יתיר", "א\"ל", "מיהו", "רביע", "לא", "חשיב", "יתר", "מרביע", "חשיב"]

abbrev returned (eighths : Nat) := if eighths ≤ 2 then 0 else eighths

theorem textualCase  :
    ((words.drop 1).take 4 = ["הן", "חסר", "הן", "יתיר"] ∧
     (words.drop 7).take 3 = ["רביע", "לא", "חשיב"]) ∧
    (returned 2 = 0 ∧ returned 3 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 10).take 3 = ["יתר", "מרביע", "חשיב"]) ∧
    (2 < n → returned n = n ∧ returned n > n - 2) := by
  refine ⟨by decide, ?_⟩
  unfold returned; split <;> omega

end Talmud.QuarterKavToleranceInLandSale
