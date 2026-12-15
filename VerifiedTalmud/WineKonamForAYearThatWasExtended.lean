import VerifiedTalmud.Catalog
/-! 63a:6–7. The added month is included: thirteen months in a leap year, twelve otherwise. Adar 1 is the first Adar, 2 the second. Plain Adar means the first. -/
namespace Talmud.WineKonamForAYearThatWasExtended
open Catalog

def paragraph6 : List String := ["מתני׳", "קונם", "יין", "שאיני", "טועם", "לשנה", "נתעברה", "השנה", "אסור", "בה", "ובעיבורה", "עד", "ראש", "אדר", "עד", "ראש", "אדר", "הראשון", "עד", "סוף", "אדר", "עד", "סוף", "אדר", "הראשון:"]
def paragraph7 : List String := ["גמ׳", "אלמא", "סתמא", "דאדר", "דקאמר", "ראשון", "הוא"]

def words : List String := paragraph6 ++ paragraph7
abbrev monthsForbidden (leap : Bool) : Nat := if leap then 13 else 12
abbrev untilAdar (plainAdar : Bool) : Nat := if plainAdar then 1 else 2

theorem textualCase  :
    ((words.drop 6).take 5 = ["נתעברה", "השנה", "אסור", "בה", "ובעיבורה"]) ∧
    (monthsForbidden true = 13 ∧ monthsForbidden false = 12) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 6 = ["אלמא", "סתמא", "דאדר", "דקאמר", "ראשון", "הוא"]) ∧
    (untilAdar true = 1 ∧ untilAdar true < untilAdar false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineKonamForAYearThatWasExtended
