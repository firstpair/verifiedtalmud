import VerifiedTalmud.Catalog
/-! 78a:1. Rather. Individual and community. -/
namespace Talmud.IndividualVersusCommunity
open Catalog

def words : List String := ["אלא", "לא", "קשיא", "כאן", "ביחיד", "כאן", "בציבור"]

abbrev differs4527 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["אלא", "לא", "קשיא"]) ∧
    (differs4527 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["כאן", "ביחיד", "כאן", "בציבור"]) ∧
    (differs4527 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IndividualVersusCommunity
