import VerifiedTalmud.Catalog
/-! 15b:6–9. Hold the immediate purchaser fixed and compare the direct transaction with a model that also counts potential resale. Keep the cited small livestock example separate from the donkey sale. After the proposed explanation is challenged, the local rule still distinguishes the two places. -/
namespace Talmud.RabbaAndTheSuspectedReseller
open Catalog

def paragraph6 : List String := ["רבה", "זבין", "ההוא", "חמרא", "לישראל", "החשיד", "למכור", "לעובד", "כוכבים", "א\"ל", "אביי", "מ\"ט", "עבד", "מר", "הכי", "א\"ל", "אנא", "לישראל", "זביני", "א\"ל", "והא", "אזיל", "ומזבין", "ליה", "לעובד", "כוכבים", "לעובד", "כוכבים", "קא", "מזבין", "לישראל", "לא", "קא", "מזבין"]
def paragraph7 : List String := ["איתיביה", "מקום", "שנהגו", "למכור", "בהמה", "דקה", "לכותים", "מוכרין", "שלא", "למכור", "אין", "מוכרין", "מ\"ט", "אילימא", "משום", "דחשידי", "ארביעה", "ומי", "חשידי", "והתניא", "אין", "מעמידין", "בהמה", "בפונדקאות", "של", "עובדי", "כוכבים", "זכרים", "אצל", "זכרים", "ונקבות", "אצל", "נקבות", "ואין", "צ\"ל", "נקבות", "אצל", "זכרים", "וזכרים", "אצל", "נקבות"]
def paragraph8 : List String := ["ואין", "מוסרין", "בהמה", "לרועה", "שלהן", "ואין", "מייחדין", "עמהם", "ואין", "מוסרין", "להם", "תינוק", "ללמדו", "ספר", "וללמדו", "אומנות", "אבל", "מעמידין", "בהמה", "בפונדקאות", "של", "כותים", "זכרים", "אצל", "נקבות", "ונקבות", "אצל", "זכרים", "ואין", "צ\"ל", "זכרים", "אצל", "זכרים", "ונקבות", "אצל", "נקבות"]
def paragraph9 : List String := ["ומוסרין", "בהמה", "לרועה", "שלהן", "ומייחדין", "עמהם", "ומוסרין", "להם", "תינוק", "ללמדו", "ספר", "וללמדו", "אומנות", "אלמא", "לא", "חשידי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev concern (direct later : Bool) := direct || later
abbrev customAllows (localConsent suspectedConduct : Bool) := localConsent && !suspectedConduct

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((words.drop 10).take 1 = ["אביי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 9 = ["רבה", "זבין", "ההוא", "חמרא", "לישראל", "החשיד", "למכור", "לעובד", "כוכבים"] ∧
     (words.drop 9).take 6 = ["א\"ל", "אביי", "מ\"ט", "עבד", "מר", "הכי"] ∧
     (words.drop 16).take 3 = ["אנא", "לישראל", "זביני"]) ∧
    (concern false r ≠ concern false false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 35).take 11 = ["מקום", "שנהגו", "למכור", "בהמה", "דקה", "לכותים", "מוכרין", "שלא", "למכור", "אין", "מוכרין"] ∧
     (words.drop 111).take 4 = ["ומוסרין", "בהמה", "לרועה", "שלהן"] ∧
     (words.drop 124).take 3 = ["אלמא", "לא", "חשידי"]) ∧
    (customAllows c false ≠ customAllows (!c) false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RabbaAndTheSuspectedReseller
