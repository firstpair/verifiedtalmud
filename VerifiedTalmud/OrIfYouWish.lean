import VerifiedTalmud.Catalog
/-! 5a:13. Yes. Alternatively. -/
namespace Talmud.OrIfYouWish
open Catalog

def words : List String := ["ואי", "בעית", "אימא"]

abbrev alt4741 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ואי"]) ∧
    (alt4741 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["בעית", "אימא"]) ∧
    (alt4741 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OrIfYouWish
