import VerifiedTalmud.Catalog
/-! 65b:7. Use doubled hours to avoid rounding. Model the comparison night in Nisan or Tishrei as twelve hours. Compare the durations at the same season, independently of the alternative contractual explanation. -/
namespace Talmud.TheSeasonalReadingOfHalfADayAndHalfANight
open Catalog

def words : List String := ["הכא", "נמי", "אימא", "גבי", "נדה", "חצי", "יום", "וחצי", "לילה", "והא", "לילה", "וחצי", "יום", "קאמר", "אלא", "אי", "לילה", "דניסן", "ותשרי", "אי", "חצי", "יום", "וחצי", "לילה", "דטבת", "ותמוז"]

abbrev doubled62 (day night : Nat) := day + night
abbrev nightOnly62 (night : Nat) := 2*night

theorem textualCase (d n : Nat) :
    ((words.drop 15).take 11 = ["אי", "לילה", "דניסן", "ותשרי", "אי", "חצי", "יום", "וחצי", "לילה", "דטבת", "ותמוז"]) ∧
    (d+n = 24 → doubled62 d n = nightOnly62 12) := by
  refine ⟨by decide, ?_⟩
  unfold doubled62 nightOnly62
  omega

theorem consequence (n d : Nat) :
    ((words.drop 20).take 6 = ["חצי", "יום", "וחצי", "לילה", "דטבת", "ותמוז"]) ∧
    (nightOnly62 n = doubled62 d n ↔ n = d) := by
  refine ⟨by decide, ?_⟩
  unfold nightOnly62 doubled62
  omega

end Talmud.TheSeasonalReadingOfHalfADayAndHalfANight
