import VerifiedTalmud.Catalog
/-! 58a:9–11. The flags mark a king of Israel and a gentile king. Either suffices, so that one who merits will see the difference between them. Troops are numbered as they passed. The first two came with noise; the third passed in silence, and Rav Sheshet said the king was coming now, since earthly kingship is like heavenly kingship (1 Kings 19:11–12). -/
namespace Talmud.KingInTheThirdTroop
open Catalog

def paragraph9 : List String := ["א\"ר", "יוחנן", "לעולם", "ישתדל", "אדם", "לרוץ", "לקראת", "מלכי", "ישראל", "ולא", "לקראת", "מלכי", "ישראל", "בלבד", "אלא", "אפי'", "לקראת", "מלכי", "עובדי", "כוכבים", "שאם", "יזכה", "יבחין", "בין", "מלכי", "ישראל", "למלכי", "עובדי", "כוכבים"]
def paragraph10 : List String := ["רב", "ששת", "סגי", "נהור", "הוה", "הוו", "קאזלי", "כולי", "עלמא", "לקבולי", "אפי", "מלכא", "וקם", "אזל", "בהדייהו", "רב", "ששת", "אשכחיה", "ההוא", "צדוקי", "אמר", "ליה", "חצבי", "לנהרא", "כגני", "לייא", "אמר", "ליה", "תא", "חזי", "דידענא", "טפי", "מינך", "חלף", "גונדא", "קמייתא", "כי", "קא", "אוושא", "אמר", "ליה", "ההוא", "צדוקי", "אתא", "מלכא", "אמר", "ליה", "רב", "ששת", "לא", "קאתי", "חלף", "גונדא", "תניינא", "כי", "קא", "אוושא", "אמר", "ליה", "ההוא", "צדוקי", "השתא", "קא", "אתי", "מלכא", "אמר", "ליה", "רב", "ששת", "לא", "קא", "אתי", "מלכא", "חליף", "תליתאי", "כי", "קא", "שתקא", "אמר", "ליה", "רב", "ששת", "ודאי", "השתא", "אתי", "מלכא"]
def paragraph11 : List String := ["אמר", "ליה", "ההוא", "צדוקי", "מנא", "לך", "הא", "אמר", "ליה", "דמלכותא", "דארעא", "כעין", "מלכותא", "דרקיעא", "דכתיב", "(מלכים", "א", "יט,", "יא)", "צא", "ועמדת", "בהר", "לפני", "ה'", "והנה", "ה'", "עובר", "ורוח", "גדולה", "וחזק", "מפרק", "הרים", "ומשבר", "סלעים", "לפני", "ה'", "לא", "ברוח", "ה'", "ואחר", "הרוח", "רעש", "לא", "ברעש", "ה'", "ואחר", "הרעש", "אש", "לא", "באש", "ה'", "ואחר", "האש", "קול", "דממה", "דקה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev runToGreet (israelKing gentileKing : Bool) := israelKing || gentileKing
abbrev kingComes (noisy : Bool) (troop : Nat) : Bool := !noisy && decide (troop = 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["א\"ר", "יוחנן", "לעולם"]) else
  if p = «rav-sheshet» then decide ((words.drop 29).take 3 = ["רב", "ששת", "סגי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 9).take 11 = ["ולא", "לקראת", "מלכי", "ישראל", "בלבד", "אלא", "אפי'", "לקראת", "מלכי", "עובדי", "כוכבים"]) ∧
    (runToGreet false g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 102).take 13 = ["חליף", "תליתאי", "כי", "קא", "שתקא", "אמר", "ליה", "רב", "ששת", "ודאי", "השתא", "אתי", "מלכא"]) ∧
    (kingComes true 1 = false ∧ kingComes true 2 = false ∧ kingComes false 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KingInTheThirdTroop
