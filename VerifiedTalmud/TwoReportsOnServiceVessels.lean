import VerifiedTalmud.Catalog
/-! 78b:17–19. Hold the guarantee of enough loaves fixed. Vary intent for consecration. Without intent the first report assumes ordinary vessels consecrate and the second denies it. The disputed special case has its own flag for each report. -/
namespace Talmud.TwoReportsOnServiceVessels
open Catalog

def paragraph17 : List String := ["אביי", "אמר", "דכולי", "עלמא", "(לאחריות)", "קא", "מיכוין", "ובכלי", "שרת", "מקדשין", "שלא", "מדעת", "קא", "מיפלגי", "מר", "סבר", "כלי", "שרת", "מקדשין", "שלא", "מדעת", "ומר", "סבר", "כלי", "שרת", "אין", "מקדשין", "שלא", "מדעת"]
def paragraph18 : List String := ["רב", "פפא", "אמר", "דכולי", "עלמא", "כלי", "שרת", "מקדשין", "שלא", "מדעת", "והכא", "בסכין", "קא", "מיפלגי", "מר", "סבר", "סכין", "מקדשת", "ככלי", "שרת", "[ומר", "סבר", "סכין", "כיון", "דלית", "ליה", "תוך", "אינה", "מקדשת", "ככלי", "שרת]"]
def paragraph19 : List String := ["ואיכא", "דאמרי", "רב", "פפא", "אמר", "דכולי", "עלמא", "כלי", "שרת", "אין", "מקדשין", "אלא", "מדעת", "והכא", "בסכין", "קא", "מיפלגי", "מר", "סבר", "סכין", "אלימא", "מכלי.", "שרת", "דאף", "על", "גב", "דלית", "ליה", "תוך", "מיקדשה", "ומר", "סבר", "סכין", "לא", "אלימא", "ליה", "מכלי", "שרת:"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev consecrates (automatic intent : Bool) := automatic || intent
abbrev specialCase (accept : Bool) := accept

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  if p = «rav-pappa» then decide ((words.drop 29).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 7 = ["אביי", "אמר", "דכולי", "עלמא", "(לאחריות)", "קא", "מיכוין"] ∧
     (words.drop 7).take 7 = ["ובכלי", "שרת", "מקדשין", "שלא", "מדעת", "קא", "מיפלגי"]) ∧
    (consecrates true i ≠ consecrates false i ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 29).take 10 = ["רב", "פפא", "אמר", "דכולי", "עלמא", "כלי", "שרת", "מקדשין", "שלא", "מדעת"] ∧
     (words.drop 60).take 13 = ["ואיכא", "דאמרי", "רב", "פפא", "אמר", "דכולי", "עלמא", "כלי", "שרת", "אין", "מקדשין", "אלא", "מדעת"]) ∧
    (consecrates true false ≠ consecrates false false ∧ (specialCase a = specialCase b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoReportsOnServiceVessels
