import VerifiedTalmud.Catalog
/-! 44a:18. The flag says whether Joshua caused the sin. Do to Ai as to Jericho. -/
namespace Talmud.AiLikeJericho
open Catalog

def words : List String := ["א\"כ", "מה", "ת\"ל", "קום", "לך", "א\"ל", "אתה", "גרמת", "להם", "והיינו", "דקאמר", "ליה", "בעי", "(יהושע", "ח,", "ב)", "ועשית", "לעי", "ולמלכה", "כאשר", "עשית", "ליריחו", "ולמלכה", "וגו'"]

abbrev caused2556 (joshua : Bool) : Bool := joshua

theorem textualCase  :
    ((words.drop 0).take 9 = ["א\"כ", "מה", "ת\"ל", "קום", "לך", "א\"ל", "אתה", "גרמת", "להם"]) ∧
    (caused2556 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 7 = ["ועשית", "לעי", "ולמלכה", "כאשר", "עשית", "ליריחו", "ולמלכה"]) ∧
    (caused2556 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AiLikeJericho
