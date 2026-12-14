import VerifiedTalmud.Catalog
/-! 23b:9–10. Let v be the whole and h the half freed. Count the mother-in-law, her daughter, the rival wife, the sister-in-law and the husband’s daughter. -/
namespace Talmud.HalfFreedAndFiveWomen
open Catalog

def paragraph9 : List String := ["חד", "אמר", "הא", "מני", "רבי", "היא", "דאמר", "המשחרר", "חצי", "עבדו", "קנה", "וחד", "אמר", "מאי", "טעמא", "דרבי", "בהא", "קסבר", "עובר", "ירך", "אמו", "הוא", "ונעשה", "כמי", "שהקנה", "לה", "אחד", "מאבריה:"]
def paragraph10 : List String := ["מתני׳", "אף", "הנשים", "שאינן", "נאמנות", "לומר", "מת", "בעלה", "נאמנות", "להביא", "את", "גיטה", "חמותה", "ובת", "חמותה", "וצרתה", "ויבמתה", "ובת", "בעלה"]

def words : List String := paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 2 = ["רבי", "היא"]) else
  false

theorem textualCase (v h : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 7).take 4 = ["המשחרר", "חצי", "עבדו", "קנה"]) ∧
    (v = 2 * h → v - h = h) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c d e : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 40).take 7 = ["חמותה", "ובת", "חמותה", "וצרתה", "ויבמתה", "ובת", "בעלה"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → a + b + c + d + e = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HalfFreedAndFiveWomen
