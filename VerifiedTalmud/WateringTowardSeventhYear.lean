import VerifiedTalmud.Catalog
/-! 6b:10–11. Number the years of the cycle and assume the vegetables sprout in the year after the watering. Use the same numbering. The year after the seventh is counted as eight here. -/
namespace Talmud.WateringTowardSeventhYear
open Catalog

def paragraph10 : List String := ["והא", "תניא", "מרביצין", "בין", "במועד", "בין", "בשביעית", "אמר", "רב", "הונא", "לא", "קשיא", "הא", "ר\"א", "בן", "יעקב", "הא", "רבנן"]
def paragraph11 : List String := ["תניא", "אידך", "מרביצין", "שדה", "לבן", "ערב", "שביעית", "כדי", "שיצאו", "ירקות", "בשביעית", "ולא", "עוד", "אלא", "שמרביצין", "שדה", "לבן", "בשביעית", "כדי", "שיצאו", "ירקות", "למוצאי", "שביעית:"]

def words : List String := paragraph10 ++ paragraph11


def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 7).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (w v : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 2).take 5 = ["מרביצין", "בין", "במועד", "בין", "בשביעית"] ∧
     (words.drop 20).take 9 = ["מרביצין", "שדה", "לבן", "ערב", "שביעית", "כדי", "שיצאו", "ירקות", "בשביעית"]) ∧
    (w = 6 → v = w + 1 → v = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w v : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 32).take 9 = ["שמרביצין", "שדה", "לבן", "בשביעית", "כדי", "שיצאו", "ירקות", "למוצאי", "שביעית:"]) ∧
    (w = 7 → v = w + 1 → v = 8 ∧ 7 < v) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WateringTowardSeventhYear
