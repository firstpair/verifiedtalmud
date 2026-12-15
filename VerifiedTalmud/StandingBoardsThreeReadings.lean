import VerifiedTalmud.Catalog
/-! 72a:12. The boards follow the orientation of the growing tree. The flag places the root end at the base. The boards support their covering and are also said to endure forever. These are alternative readings alongside the direction of growth. -/
namespace Talmud.StandingBoardsThreeReadings
open Catalog

def words : List String := ["אמר", "רבי", "חמא", "ברבי", "חנינא", "מאי", "דכתיב", "(שמות", "כו,", "טו)", "עצי", "שטים", "עומדים", "שעומדים", "דרך", "גדילתן", "דבר", "אחר", "עומדים", "שמעמידין", "את", "צפויין", "ד\"א", "עומדים", "שמא", "תאמר", "אבד", "סברן", "ובטל", "סכויין", "ת\"ל", "עומדים", "שעומדין", "לעולם", "ולעולמים"]

abbrev upright (rootAtBase : Bool) := rootAtBase
abbrev readings : List String := ["growth", "support", "endurance"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 1).take 4 = ["רבי", "חמא", "ברבי", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 10).take 6 = ["עצי", "שטים", "עומדים", "שעומדים", "דרך", "גדילתן"]) ∧
    (upright true = true ∧ upright false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 19).take 3 = ["שמעמידין", "את", "צפויין"] ∧
     (words.drop 32).take 3 = ["שעומדין", "לעולם", "ולעולמים"]) ∧
    (readings.length = 3 ∧ readings.drop 1 = ["support", "endurance"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StandingBoardsThreeReadings
