import VerifiedTalmud.Catalog
/-! 45a:9–10. He answered three years and a day; count in whole years. From three on, the years after that age add back to the age itself. She married at six although three was possible, so she lost three years in her father’s house. Yusteni and her father Asveirus are not in the catalog. -/
namespace Talmud.YusteniBeforeRabbi
open Catalog

def paragraph9 : List String := ["ת\"ר", "מעשה", "ביוסטני", "בתו", "של", "אסוירוס", "בן", "אנטנינוס", "שבאת", "לפני", "רבי", "אמרה", "לו", "רבי", "אשה", "בכמה", "ניסת", "אמר", "לה", "בת", "ג'", "שנים", "ויום", "אחד"]
def paragraph10 : List String := ["ובכמה", "מתעברת", "אמר", "לה", "בת", "י\"ב", "שנה", "ויום", "אחד", "אמרה", "לו", "אני", "נשאתי", "בשש", "וילדתי", "בשבע", "אוי", "לשלש", "שנים", "שאבדתי", "בבית", "אבא"]

def words : List String := paragraph9 ++ paragraph10
abbrev lostYears (minAge actualAge : Nat) : Nat := actualAge - minAge

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 9).take 2 = ["לפני", "רבי"]) else
  if p = «antoninus1» then decide ((words.drop 7).take 1 = ["אנטנינוס"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «antoninus1» = true ∧
     (words.drop 14).take 3 = ["אשה", "בכמה", "ניסת"]) ∧
    (3 ≤ w → lostYears 3 w + 3 = w) := by
  refine ⟨by decide, ?_⟩
  unfold lostYears
  omega

theorem consequence (y : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «antoninus1» = true ∧
     (words.drop 35).take 5 = ["אני", "נשאתי", "בשש", "וילדתי", "בשבע"]) ∧
    (y = 6 → lostYears 3 y = 3) := by
  refine ⟨by decide, ?_⟩
  unfold lostYears
  omega

end Talmud.YusteniBeforeRabbi
