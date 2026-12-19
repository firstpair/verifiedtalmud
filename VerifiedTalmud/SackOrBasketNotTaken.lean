import VerifiedTalmud.Catalog
/-! 29b:7. The flag says whether he usually carries such things. He need not take it. -/
namespace Talmud.SackOrBasketNotTaken
open Catalog

def words : List String := ["מצא", "שק", "או", "קופה", "וכל", "דבר", "שאין", "דרכו", "ליטול", "הרי", "זה", "לא", "יטול:"]

abbrev take3631 (usuallyCarried : Bool) : Bool := usuallyCarried

theorem textualCase  :
    ((words.drop 0).take 4 = ["מצא", "שק", "או", "קופה"]) ∧
    (take3631 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 9 = ["וכל", "דבר", "שאין", "דרכו", "ליטול", "הרי", "זה", "לא", "יטול:"]) ∧
    (take3631 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SackOrBasketNotTaken
