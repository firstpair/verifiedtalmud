import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 15a:15–16. Count the descent and the ascent once each. Count the side of Israel and the side of the Egyptians once each, as in the exposition of Rabba bar Mari. -/
namespace Talmud.RebellionAtTheSea
open Catalog

def paragraph15 : List String := ["שנים", "בים", "אחת", "בירידה", "ואחת", "בעלייה", "בירידה", "דכתיב", "(שמות", "יד,", "יא)", "המבלי", "אין", "קברים", "במצרים"]
def paragraph16 : List String := ["בעלייה", "כדרב", "הונא", "דא\"ר", "הונא", "ישראל", "שבאותו", "הדור", "מקטני", "אמנה", "היו", "כדרבה", "בר", "מרי", "דאמר", "רבה", "בר", "מרי", "מאי", "דכתיב", "{תהילים", "קי", "}", "וימרו", "על", "ים", "בים", "סוף", "ויושיעם", "למען", "שמו", "מלמד", "שהיו", "ישראל", "ממרים", "באותה", "שעה", "ואומרים", "כשם", "שאנו", "עולים", "מצד", "זה", "כך", "מצרים", "עולים", "מצד", "אחר"]

def words : List String := paragraph15 ++ paragraph16


def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-mari» then decide ((words.drop 30).take 3 = ["רבה", "בר", "מרי"]) else
  if p = «rav-huna» then decide ((words.drop 17).take 1 = ["הונא"]) else
  false

theorem textualCase (d u : Nat) :
    (inPassage «rabbah-b-mari» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 6 = ["שנים", "בים", "אחת", "בירידה", "ואחת", "בעלייה"]) ∧
    (d = 1 → u = 1 → d + u = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbah-b-mari» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 53).take 10 = ["כשם", "שאנו", "עולים", "מצד", "זה", "כך", "מצרים", "עולים", "מצד", "אחר"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RebellionAtTheSea
