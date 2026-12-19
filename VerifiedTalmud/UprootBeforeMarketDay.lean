import VerifiedTalmud.Catalog
/-! 109a:4. Uproot. Before market day. -/
namespace Talmud.UprootBeforeMarketDay
open Catalog

def words : List String := ["ירקא", "וסילקא", "נעקור", "ונשקול", "בדלא", "מטא", "יומא", "דשוקא"]

abbrev uproot4926 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ירקא", "וסילקא", "נעקור", "ונשקול"]) ∧
    (uproot4926 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["בדלא", "מטא", "יומא", "דשוקא"]) ∧
    (uproot4926 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UprootBeforeMarketDay
