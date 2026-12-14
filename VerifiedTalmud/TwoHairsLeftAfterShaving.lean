import VerifiedTalmud.Catalog
/-! 42a:2–4. The first flag marks that most of the act was done; outside a verse demanding all of it, the majority counts by Torah law. The pure nazirite is compared to the impure one, for whom the verse demands every hair; the second flag marks that demand. -/
namespace Talmud.TwoHairsLeftAfterShaving
open Catalog

def paragraph2 : List String := ["אמר", "מר", "וכולם", "שגילחו", "שלא", "בתער", "או", "ששיירו", "שתי", "שערות", "לא", "עשו", "ולא", "כלום", "אמר", "רב", "אחא", "בריה", "דרב", "איקא", "זאת", "אומרת", "רובו", "ככולו", "מדאורייתא"]
def paragraph3 : List String := ["ממאי", "מדגלי", "רחמנא", "גבי", "נזיר", "(במדבר", "ו,", "ט)", "ביום", "השביעי", "יגלחנו", "הכא", "הוא", "דעד", "דאיכא", "כולו", "הא", "בעלמא", "רובו", "ככולו"]
def paragraph4 : List String := ["מתקיף", "לה", "ר'", "יוסי", "ברבי", "חנינא", "האי", "בנזיר", "טמא", "כתיב", "מחכו", "עלה", "במערבא", "מכדי", "נזיר", "טמא", "דבתער", "מנלן", "מנזיר", "טהור", "יליף", "ליתי", "נזיר", "טהור", "ולילף", "מנזיר", "טמא", "מה", "טמא", "כי", "שייר", "שתי", "שערות", "ולא", "כלום", "עבד", "הכא", "נמי", "כי", "שייר", "שתי", "שערות", "ולא", "כלום", "עבד"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev majorityCounts (majorityDone verseDemandsAll : Bool) := majorityDone && !verseDemandsAll

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 15).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 48).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 20).take 5 = ["זאת", "אומרת", "רובו", "ככולו", "מדאורייתא"]) ∧
    (majorityCounts m false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 81).take 9 = ["הכא", "נמי", "כי", "שייר", "שתי", "שערות", "ולא", "כלום", "עבד"]) ∧
    (majorityCounts m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoHairsLeftAfterShaving
