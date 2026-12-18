import VerifiedTalmud.Catalog
/-! 18a:9. The Gemara asks whether the list is complete. Nine stores. -/
namespace Talmud.NineStores
open Catalog

def words : List String := ["ותו", "ליכא", "והאיכא", "תשע", "חנויות"]

abbrev listed2682 (case : String) : Bool := case != "nine stores"

theorem textualCase  :
    ((words.drop 0).take 2 = ["ותו", "ליכא"]) ∧
    (listed2682 "nine stores" = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["והאיכא", "תשע", "חנויות"]) ∧
    (listed2682 "nine stores" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NineStores
