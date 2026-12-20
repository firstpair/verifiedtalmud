import VerifiedTalmud.Catalog
/-! 84a:1, 84a:7. Rav Ḥisda’s buyer paid six for five. Keep the original right of rescission with that buyer. At any later price from eight onward the buyer gains at least two by keeping the purchase. The alternative to Rav Pappa’s account uses roses at one time and the entrance of Gehenna at the other. Each reported order assigns the roses to just one time. No physical cause is inferred. -/
namespace Talmud.ThePriceRiseAndTheRedSky
open Catalog

def paragraph1 : List String := ["דאמר", "ליה", "אילו", "לא", "אוניתן", "לא", "הוה", "מצית", "הדרת", "בך", "השתא", "דאוניתן", "מצית", "הדרת", "בך", "ותנא", "תונא", "יפות", "ונמצאו", "רעות", "לוקח", "יכול", "לחזור", "בו", "ולא", "מוכר"]
def paragraph7 : List String := ["ולמאי", "דסליק", "דעתין", "מעיקרא", "הא", "קא", "סמקא", "צפרא", "ופניא", "בצפרא", "דחלפא", "אבי", "וורדי", "דגן", "עדן", "בפניא", "דחלפא", "אפתחא", "דגיהנם", "ואיכא", "דאמרי", "איפכא:"]
def context83bp8 : List String := ["גמ׳", "אמר", "רב", "חסדא", "מכר", "לו", "שוה", "חמש", "בשש", "והוקר", "ועמד", "על", "שמנה", "מי", "נתאנה", "לוקח", "לוקח", "יכול", "לחזור", "בו", "ולא", "מוכר", "משום"]
def context84ap5 : List String := ["שחמתית", "ונמצאת", "לבנה", "כו':", "אמר", "רב", "פפא", "מדקתני", "לבנה", "ש\"מ", "האי", "שמשא", "סומקתי", "היא", "תדע", "דקא", "סמקא", "צפרא", "ופניא", "והאי", "דלא", "קא", "חזינן", "כוליה", "יומא", "נהורין", "הוא", "דלא", "ברי"]
def words : List String := paragraph1 ++ paragraph7

def mayCancel (overcharged seller : Bool) := overcharged && !seller
def roses (reversedOrder morning : Bool) := morning != reversedOrder

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context83bp8.drop 1).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rav-pappa» then decide ((context84ap5.drop 4).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem risingPrice (later : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 2).take 8 = ["אילו", "לא", "אוניתן", "לא", "הוה", "מצית", "הדרת", "בך"] ∧
     (words.drop 20).take 6 = ["לוקח", "יכול", "לחזור", "בו", "ולא", "מוכר"]) ∧
    (8 ≤ later → 2 ≤ later - 6 ∧ mayCancel true true = false ∧ mayCancel true false = true) := by
  refine ⟨by decide, ?_⟩
  simp [mayCancel] <;> omega

theorem twoAccounts (rev : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 30).take 5 = ["הא", "קא", "סמקא", "צפרא", "ופניא"] ∧
     (words.drop 45).take 3 = ["ואיכא", "דאמרי", "איפכא:"]) ∧
    (roses rev true ≠ roses rev false ∧ roses rev true = roses (!rev) false) := by
  refine ⟨by decide, ?_⟩
  cases rev <;> decide

end Talmud.ThePriceRiseAndTheRedSky
