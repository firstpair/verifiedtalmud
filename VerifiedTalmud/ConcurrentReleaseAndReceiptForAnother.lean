import VerifiedTalmud.Catalog
/-! 25b:1–2. Fix the partial release described here. Count simultaneous acquisition as a route for oneself. If mother and fetus are distinct, test receipt for another under the baraita’s common-master restriction. -/
namespace Talmud.ConcurrentReleaseAndReceiptForAnother
open Catalog

def paragraph1 : List String := ["המשחרר", "חצי", "עבדו", "יצא", "לחירות", "גיטו", "וידו", "באין", "כאחת"]
def paragraph2 : List String := ["ואי", "אמרת", "שיירו", "משוייר", "עובר", "לאו", "ירך", "אמו", "הוא", "אמאי", "זכתה", "לו", "והא", "תניא", "נראין", "שהעבד", "זוכה", "לקבל", "גט", "שחרור", "של", "חברו", "מיד", "רבו", "שאינו", "שלו", "ולא", "מיד", "רבו", "שלו", "אלא", "ש\"מ", "אם", "שיירו", "אינו", "משוייר", "ותיובתא", "דרבי", "יוחנן", "תיובתא"]

def words : List String := paragraph1 ++ paragraph2
abbrev route (ownRelease sameMaster : Bool) := ownRelease || !sameMaster

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 46).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 9 = ["המשחרר", "חצי", "עבדו", "יצא", "לחירות", "גיטו", "וידו", "באין", "כאחת"]) ∧
    (route true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 16 = ["נראין", "שהעבד", "זוכה", "לקבל", "גט", "שחרור", "של", "חברו", "מיד", "רבו", "שאינו", "שלו", "ולא", "מיד", "רבו", "שלו"] ∧
     (words.drop 45).take 4 = ["ותיובתא", "דרבי", "יוחנן", "תיובתא"]) ∧
    (route false m = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ConcurrentReleaseAndReceiptForAnother
