import VerifiedTalmud.Catalog
/-! 48a:15. Neither. Impossible. -/
namespace Talmud.NeitherHalitzaNorLevirate
open Catalog

def words : List String := ["ולתני", "בא", "העליון", "ר\"מ", "אומר", "לא", "חולצת", "ולא", "מתיבמת", "וחכ\"א", "או", "חולצת", "או", "מתיבמת", "ואנא", "ידענא", "משום", "דאי", "אפשר", "הוא"]

abbrev possible4617 : Bool := false

theorem textualCase  :
    ((words.drop 3).take 6 = ["ר\"מ", "אומר", "לא", "חולצת", "ולא", "מתיבמת"]) ∧
    (possible4617 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 4 = ["משום", "דאי", "אפשר", "הוא"]) ∧
    (possible4617 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeitherHalitzaNorLevirate
