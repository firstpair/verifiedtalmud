import VerifiedTalmud.Catalog
/-! 18a:17–18. The flag marks a reading that includes both ends, as Rabbi holds. Excluding both ends leaves five days; including them gives seven. -/
namespace Talmud.UntilAndIncludingUntil
open Catalog

def paragraph17 : List String := ["לימא", "מתני'", "דלא", "כרבי", "דאי", "רבי", "האמר", "עד", "ועד", "בכלל"]
def paragraph18 : List String := ["דתניא", "(שמות", "יב,", "טו)", "מיום", "הראשון", "ועד", "יום", "השביעי", "יכול", "ראשון", "ולא", "ראשון", "בכלל", "שביעי", "ולא", "שביעי", "בכלל"]

def words : List String := paragraph17 ++ paragraph18
def daysCounted (first last : Nat) (inclusive : Bool) : Nat := if inclusive then last - first + 1 else last - first - 1

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 5).take 2 = ["רבי", "האמר"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 7).take 3 = ["עד", "ועד", "בכלל"]) ∧
    (daysCounted 1 7 true = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 14).take 5 = ["מיום", "הראשון", "ועד", "יום", "השביעי"]) ∧
    (daysCounted 1 7 true = 7 ∧ daysCounted 1 7 false = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntilAndIncludingUntil
