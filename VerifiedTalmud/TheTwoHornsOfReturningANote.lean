import VerifiedTalmud.Catalog
/-! 12b:18. In the challenge to Rabbi Meir, hold acknowledgment fixed. A note antedating the actual loan can expose intervening purchasers if it carries a lien. Compare only this risk. Under the question’s premise that even an unsecured note reaches free assets, denial prevents safe return under either lien status. The Rabbis explicitly withhold both sorts. -/
namespace Talmud.TheTwoHornsOfReturningANote
open Catalog

def words : List String := ["גמ׳", "במאי", "עסקינן", "אילימא", "כשחייב", "מודה", "כי", "יש", "בהן", "אחריות", "נכסים", "אמאי", "לא", "יחזיר", "הא", "מודה", "ואי", "כשאין", "חייב", "מודה", "כי", "אין", "בהן", "אחריות", "נכסים", "אמאי", "יחזיר", "נהי", "דלא", "גבי", "ממשעבדי", "מבני", "חרי", "מגבא", "גבי"]
def context12bp16 : List String := ["מתני׳", "מצא", "שטרי", "חוב", "אם", "יש", "בהן", "אחריות", "נכסים", "לא", "יחזיר", "שבית", "דין", "נפרעין", "מהן", "אין", "בהן", "אחריות", "נכסים", "יחזיר", "שאין", "בית", "דין", "נפרעין", "מהן", "דברי", "רבי", "מאיר"]
def context12bp17 : List String := ["וחכמים", "אומרים", "בין", "כך", "ובין", "כך", "לא", "יחזיר", "מפני", "שבית", "דין", "נפרעין", "מהן:"]
def context12bp19 : List String := ["לעולם", "כשחייב", "מודה", "והכא", "היינו", "טעמא", "דחיישינן", "שמא", "כתב", "ללות", "בניסן", "ולא", "לוה", "עד", "תשרי", "ואתי", "למטרף", "לקוחות", "שלא", "כדין"]


def seeminglySafe (acknowledged lienFree priorPurchases : Bool) :=
  acknowledged && (lienFree || !priorPurchases)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context12bp16.drop 25).take 3 = ["דברי", "רבי", "מאיר"]) else
  false

theorem admission (intervening : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (context12bp19.drop 7).take 8 = ["שמא", "כתב", "ללות", "בניסן", "ולא", "לוה", "עד", "תשרי"] ∧
     (words.drop 3).take 11 = ["אילימא", "כשחייב", "מודה", "כי", "יש", "בהן", "אחריות", "נכסים", "אמאי", "לא", "יחזיר"]) ∧
    ((seeminglySafe true false intervening ≠ seeminglySafe true true intervening ↔ intervening = true)) := by
  refine ⟨by decide, ?_⟩
  cases intervening <;> decide

theorem denial (lienFree intervening : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (context12bp17.drop 2).take 6 = ["בין", "כך", "ובין", "כך", "לא", "יחזיר"] ∧
     (words.drop 16).take 4 = ["ואי", "כשאין", "חייב", "מודה"] ∧
     (words.drop 27).take 8 = ["נהי", "דלא", "גבי", "ממשעבדי", "מבני", "חרי", "מגבא", "גבי"]) ∧
    (seeminglySafe false lienFree intervening = false ∧ seeminglySafe true true intervening = true) := by
  refine ⟨by decide, ?_⟩
  cases lienFree <;> cases intervening <;> decide

end Talmud.TheTwoHornsOfReturningANote
