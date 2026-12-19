import VerifiedTalmud.Catalog
/-! 131b:9. Wife. Gift. -/
namespace Talmud.BetrothedDivorcedGift
open Catalog

def words : List String := ["אשתו", "ארוסה", "ואשתו", "גרושה", "במתנה"]

abbrev gift5652 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["אשתו", "ארוסה"]) ∧
    (gift5652 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["ואשתו", "גרושה", "במתנה"]) ∧
    (gift5652 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothedDivorcedGift
