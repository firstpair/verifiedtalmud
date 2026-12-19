import VerifiedTalmud.Catalog
/-! 8b:7. Judged by it. Burning like an oven. -/
namespace Talmud.WickedJudgedByOven
open Catalog

def words : List String := ["והרשעים", "נידונין", "בה", "שנאמר", "הנה", "יום", "בא", "בוער", "כתנור", "וגו':"]

abbrev burns4951 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["והרשעים", "נידונין", "בה"]) ∧
    (burns4951 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 6 = ["הנה", "יום", "בא", "בוער", "כתנור", "וגו':"]) ∧
    (burns4951 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WickedJudgedByOven
