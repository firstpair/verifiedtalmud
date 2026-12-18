import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 38a:9. Isolate the intent issue in Yohanan’s reported ruling. Singeing may heat the ear without the purpose of cooking it. The final reading assigns the purpose of hardening, excluding cooking intent. In this model the incidental heating of the gourd never supplies the missing intent. -/
namespace Talmud.IncidentalCookingAndThePeg
open Catalog

def words : List String := ["גופא", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "האי", "עובד", "כוכבים", "דחריך", "רישא", "שרי", "למיכל", "מיניה", "אפילו", "מריש", "אוניה", "אמר", "רבינא", "הלכך", "האי", "עובד", "כוכבים", "דשדא", "סיכתא", "לאתונא", "וקבר", "בה", "ישראל", "קרא", "מעיקרא", "שפיר", "דמי", "פשיטא", "מהו", "דתימא", "לבשולי", "מנא", "קא", "מיכוין", "קמ\"ל", "לשרורי", "מנא", "קא", "מיכוין"]

abbrev concern151 (cooked cookingIntent : Bool) := cooked && cookingIntent

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 2).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["א\"ר", "יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 20).take 1 = ["רבינא"]) else
  false

theorem textualCase  :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 8 = ["דחריך", "רישא", "שרי", "למיכל", "מיניה", "אפילו", "מריש", "אוניה"]) ∧
    (concern151 true false = false ∧ concern151 true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 2 = ["שפיר", "דמי"] ∧
     (words.drop 38).take 4 = ["לבשולי", "מנא", "קא", "מיכוין"] ∧
     (words.drop 43).take 4 = ["לשרורי", "מנא", "קא", "מיכוין"]) ∧
    (concern151 c false = false ∧ concern151 c true = c)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.IncidentalCookingAndThePeg
