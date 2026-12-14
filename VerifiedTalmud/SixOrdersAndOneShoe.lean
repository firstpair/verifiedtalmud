import VerifiedTalmud.Catalog
/-! 24b:1–2. Then study centred on one order, Nezikin; now all six are taught. For Rav Yehuda, of the earlier generation, though the later one teaches Uktzin in thirteen sessions. -/
namespace Talmud.SixOrdersAndOneShoe
open Catalog

def paragraph1 : List String := ["בנזיקין", "הוה", "ואנן", "קא", "מתנינן", "בשיתא", "סדרין", "וכי", "הוה", "מטי", "רב", "יהודה", "בעוקצין", "האשה", "שכובשת", "ירק", "בקדירה", "ואמרי", "לה", "זיתים", "שכבשן", "בטרפיהן", "טהורין", "אמר", "הויי'", "דרב", "ושמואל", "קא", "חזינא", "הכא"]
def paragraph2 : List String := ["ואנן", "קא", "מתנינן", "בעוקצין", "תליסר", "מתיבתא", "ואילו", "רב", "יהודה", "כי", "הוה", "שליף", "חד", "מסאנא", "אתי", "מיטרא", "ואנן", "קא", "צווחינן", "כולי", "יומא", "וליכא", "דאשגח", "בן", "אי", "משום", "עובדא", "אי", "איכא", "דחזא", "מידי", "לימא", "אבל", "מה", "יעשו", "גדולי", "הדור", "שאין", "דורן", "דומה", "יפה"]

def words : List String := paragraph1 ++ paragraph2
abbrev added (thenOrders nowOrders : Nat) : Nat := nowOrders - thenOrders
abbrev rainComes (shoesRemoved : Nat) (earlierGeneration : Bool) : Bool := earlierGeneration && 1 ≤ shoesRemoved

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 9).take 4 = ["מטי", "רב", "יהודה", "בעוקצין"]) else
  if p = «rav» then decide ((words.drop 24).take 3 = ["הויי'", "דרב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 26).take 3 = ["ושמואל", "קא", "חזינא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 5 = ["ואנן", "קא", "מתנינן", "בשיתא", "סדרין"]) ∧
    (added 1 6 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 30).take 6 = ["ואנן", "קא", "מתנינן", "בעוקצין", "תליסר", "מתיבתא"] ∧
     (words.drop 39).take 7 = ["כי", "הוה", "שליף", "חד", "מסאנא", "אתי", "מיטרא"]) ∧
    (rainComes 1 true = true ∧ rainComes 1 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixOrdersAndOneShoe
