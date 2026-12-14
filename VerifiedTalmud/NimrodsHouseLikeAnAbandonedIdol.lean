import VerifiedTalmud.Catalog
/-! 53b:12–13. If they left it in peacetime it is permitted; in wartime they are presumed to intend to return. Though God scattered its builders, they could have returned; since they did not, they nullified it. -/
namespace Talmud.NimrodsHouseLikeAnAbandonedIdol
open Catalog

def paragraph12 : List String := ["מתני׳", "עבודת", "כוכבים", "שהניחוה", "עובדיה", "בשעת", "שלום", "מותרת", "בשעת", "מלחמה", "אסורה", "בימוסיאות", "של", "מלכים", "הרי", "אלו", "מותרות", "מפני", "שמעמידין", "אותה", "בשעה", "שהמלכים", "עוברים:"]
def paragraph13 : List String := ["גמ׳", "אמר", "רבי", "ירמיה", "בר", "אבא", "אמר", "רב", "בית", "נמרוד", "הרי", "היא", "כעבודת", "כוכבים", "שהניחוה", "עובדיה", "בשעת", "שלום", "ומותר", "אע\"ג", "דכי", "בדרינהו", "רחמנא", "כשעת", "מלחמה", "דמי", "אי", "בעיא", "למיהדר", "הדור", "מדלא", "הדור", "בטולי", "בטלה:"]

def words : List String := paragraph12 ++ paragraph13
abbrev permittedIdol (abandoned inPeacetime : Bool) := abandoned && inPeacetime
abbrev nullified (couldReturn returned : Bool) := couldReturn && !returned

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 26).take 3 = ["ירמיה", "בר", "אבא"]) else
  if p = «rav» then decide ((words.drop 29).take 2 = ["אמר", "רב"]) else
  if p = «nimrod» then decide ((words.drop 32).take 1 = ["נמרוד"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «nimrod» = true ∧
     (words.drop 5).take 6 = ["בשעת", "שלום", "מותרת", "בשעת", "מלחמה", "אסורה"]) ∧
    (permittedIdol true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «nimrod» = true ∧
     (words.drop 49).take 8 = ["אי", "בעיא", "למיהדר", "הדור", "מדלא", "הדור", "בטולי", "בטלה:"]) ∧
    (nullified true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.NimrodsHouseLikeAnAbandonedIdol
