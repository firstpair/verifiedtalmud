import VerifiedTalmud.Catalog
/-! 35b:2–4. The flags record that the strap tore and that the binding must be whole, as Rav Yosef reads the verse. The flags record an accessory of holiness and a remnant. Remnants of the sky-blue thread and of hyssop are accessories of a commandment only, as the sons of Rabbi Ḥiyya taught; straps are accessories of holiness. -/
namespace Talmud.TornStrapOfTefillin
open Catalog

def paragraph2 : List String := ["אביי", "הוה", "יתיב", "קמיה", "דרב", "יוסף", "איפסיק", "ליה", "רצועה", "דתפילי", "א\"ל", "מהו", "למיקטריה", "א\"ל", "וקשרתם", "כתיב", "שתהא", "קשירה", "תמה"]
def paragraph3 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרב", "יוסף", "לרב", "אשי", "מהו", "למיתפריה", "ועייליה", "לתפירה", "לגאו", "אמר", "פוק", "חזי", "מה", "עמא", "דבר"]
def paragraph4 : List String := ["אמר", "רב", "פפא", "גרדומי", "רצועות", "כשירות", "ולאו", "מילתא", "היא", "מדאמרי", "בני", "רבי", "חייא", "גרדומי", "תכלת", "וגרדומי", "אזוב", "כשירין", "התם", "הוא", "דתשמישי", "מצוה", "נינהו", "אבל", "הכא", "דתשמישי", "קדושה", "נינהו", "לא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev mayKnot (strapTore bindingMustBeWhole : Bool) := !(strapTore && bindingMustBeWhole)
abbrev remnantFit (itemOfHoliness remnant : Bool) := !(itemOfHoliness && remnant)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אביי", "הוה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 5).take 2 = ["יוסף", "איפסיק"]) else
  if p = «rav-aha-b-yosef» then decide ((words.drop 21).take 4 = ["אחא", "בריה", "דרב", "יוסף"]) else
  if p = «rav-ashi» then decide ((words.drop 26).take 2 = ["אשי", "מהו"]) else
  if p = «rav-pappa» then decide ((words.drop 39).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-aha-b-yosef» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 14).take 5 = ["וקשרתם", "כתיב", "שתהא", "קשירה", "תמה"]) ∧
    (mayKnot true w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-aha-b-yosef» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 41).take 6 = ["גרדומי", "רצועות", "כשירות", "ולאו", "מילתא", "היא"]) ∧
    (remnantFit false r = true ∧ (remnantFit true r = true ↔ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TornStrapOfTefillin
