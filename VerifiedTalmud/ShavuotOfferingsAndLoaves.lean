import VerifiedTalmud.Catalog
/-! 45b:6–7. The flag says whether the offering is listed in Numbers. In the Land both sets were offered. The flags say whether the sheep and the loaves are present. The sheep permit themselves; nothing permits the loaves. -/
namespace Talmud.ShavuotOfferingsAndLoaves
open Catalog

def paragraph6 : List String := ["שכל", "האמור", "בחומש", "הפקודים", "קרב", "במדבר", "וכל", "האמור", "בתורת", "כהנים", "אין", "קרב", "במדבר", "משבאו", "לארץ", "קרבו", "אלו", "ואלו"]
def paragraph7 : List String := ["מפני", "מה", "אני", "אומר", "יקרבו", "כבשים", "בלא", "לחם", "מפני", "שהכבשים", "מתירין", "את", "עצמן", "ולא", "הלחם", "בלא", "כבשים", "שאין", "לו", "מי", "יתירנו:"]

def words : List String := paragraph6 ++ paragraph7
abbrev inWilderness2359 (numbers : Bool) : Bool := numbers
abbrev permitted2359 (sheep bread : Bool) : Bool := sheep

theorem textualCase  :
    ((words.drop 0).take 18 = ["שכל", "האמור", "בחומש", "הפקודים", "קרב", "במדבר", "וכל", "האמור", "בתורת", "כהנים", "אין", "קרב", "במדבר", "משבאו", "לארץ", "קרבו", "אלו", "ואלו"]) ∧
    (inWilderness2359 true = true ∧ inWilderness2359 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 13 = ["מפני", "שהכבשים", "מתירין", "את", "עצמן", "ולא", "הלחם", "בלא", "כבשים", "שאין", "לו", "מי", "יתירנו:"]) ∧
    (permitted2359 true false = true ∧ permitted2359 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShavuotOfferingsAndLoaves
