import VerifiedTalmud.Catalog
/-! 44a:5. The flag says whether the gift was first. Because of the creditor’s law. -/
namespace Talmud.GiftThenSale
open Catalog

def words : List String := ["וכל", "שכן", "ראשון", "במתנה", "ושני", "במכר", "דאמרינן", "משום", "דינא", "דבעל", "חוב", "הוא", "דכתב", "כן"]

abbrev creditorFear2957 (giftFirst : Bool) : Bool := giftFirst

theorem textualCase  :
    ((words.drop 0).take 6 = ["וכל", "שכן", "ראשון", "במתנה", "ושני", "במכר"]) ∧
    (creditorFear2957 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 8 = ["דאמרינן", "משום", "דינא", "דבעל", "חוב", "הוא", "דכתב", "כן"]) ∧
    (creditorFear2957 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiftThenSale
