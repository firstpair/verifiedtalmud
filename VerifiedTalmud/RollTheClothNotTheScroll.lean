import VerifiedTalmud.Catalog
/-! 32a:16. The first flag marks moving the scroll, the second moving the cloth. It is better to roll the cloth around a still scroll. Moving the scroll itself is never the proper way, whatever is done with the cloth. Rabbi Yannai son of Rabbi Yannai the Elder says this in the name of Rabbi Yannai the Great; neither has a separate catalog entry, so both stay unnamed here. -/
namespace Talmud.RollTheClothNotTheScroll
open Catalog

def words : List String := ["אמר", "רבי", "ינאי", "בריה", "דרבי", "ינאי", "סבא", "משמיה", "דרבי", "ינאי", "רבה", "מוטב", "תיגלל", "המטפחת", "ואל", "יגלל", "ספר", "תורה:"]

abbrev rollCloth (scrollMoves clothMoves : Bool) : Bool := clothMoves && !scrollMoves

theorem textualCase (c : Bool) :
    ((words.drop 11).take 3 = ["מוטב", "תיגלל", "המטפחת"]) ∧
    (rollCloth false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 14).take 3 = ["ואל", "יגלל", "ספר"]) ∧
    (rollCloth true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RollTheClothNotTheScroll
