import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 31a:4, 31a:6. When initial removal is necessary, the necessity test links the damage to placement. A test based on inability to recall the object differs exactly when the carrier can still turn back, unlike the released arrow. Changing one’s mind leaves no original removal for carrying out. The later answer instead starts with that intent and interrupts the sequence by a stop. Each blocks continuity of the original lift, on different grounds. -/
namespace Talmud.ReversibilityAndNecessarySteps
open Catalog

def paragraph4 : List String := ["מאי", "איכא", "בין", "האי", "לישנא", "להאי", "לישנא", "איכא", "בינייהו", "המעביר", "סכין", "ברה\"ר", "וקרע", "שיראין", "בהליכתו", "להך", "לישנא", "דאמרת", "אי", "אפשר", "להנחה", "בלא", "עקירה", "הכא", "נמי", "אי", "אפשר", "להנחה", "בלא", "עקירה", "להך", "לישנא", "דאמרת", "לא", "מצי", "מהדר", "לה", "הכא", "מצי", "מהדר", "לה"]
def paragraph6 : List String := ["ואמאי", "הכא", "נמי", "לימא", "הגבהה", "צורך", "הוצאה", "היא", "הכא", "במאי", "עסקינן", "כגון", "שהגביהו", "על", "מנת", "להצניעו", "ונמלך", "עליו", "והוציאו"]
def context31ap2 : List String := ["גופא", "אמר", "רב", "חסדא", "מודה", "רבי", "נחוניא", "בן", "הקנה", "בגונב", "חלבו", "של", "חבירו", "ואכלו", "שהוא", "חייב", "שכבר", "נתחייב", "בגנבה", "קודם", "שיבא", "לידי", "איסור", "חלב", "לימא", "פליגא", "דרבי", "אבין", "דאמר", "רבי", "אבין", "הזורק", "חץ", "מתחילת", "ארבע", "לסוף", "ארבע", "וקרע", "שיראין", "בהליכתו", "פטור", "שעקירה", "צורך", "הנחה", "היא", "הכא", "נמי", "הגבהה", "צורך", "אכילה", "היא"]
def context31ap5 : List String := ["גופא", "אמר", "רבי", "אבין", "הזורק", "חץ", "מתחלת", "ארבע", "לסוף", "ארבע", "וקרע", "שיראין", "בהליכתו", "פטור", "שעקירה", "צורך", "הנחה", "היא", "מתיב", "רב", "ביבי", "בר", "אביי", "הגונב", "כיס", "בשבת", "חייב", "שכבר", "נתחייב", "בגניבה", "קודם", "שיבא", "לידי", "איסור", "סקילה", "היה", "מגרר", "ויוצא", "מגרר", "ויוצא", "פטור", "שהרי", "איסור", "שבת", "וגניבה", "באין", "כאחד"]
def context31ap3 : List String := ["הכי", "השתא", "התם", "אי", "אפשר", "להנחה", "בלא", "עקירה", "הכא", "אפשר", "לאכילה", "בלא", "הגבהה", "דאי", "בעי", "גחין", "ואכיל", "אי", "נמי", "התם", "אי", "בעי", "לאהדורה", "לא", "מצי", "מהדר", "לה", "הכא", "מצי", "מהדר", "לה"]
def context31ap7 : List String := ["וכי", "האי", "גוונא", "מי", "חייב", "והאמר", "רב", "סימון", "אמר", "רבי", "אמי", "אמר", "רבי", "יוחנן", "המפנה", "חפצים", "מזוית", "לזוית", "ונמלך", "עליהם", "והוציאן", "פטור", "שלא", "היתה", "עקירה", "משעה", "ראשונה", "לכך"]
def context31ap8 : List String := ["לא", "תימא", "ע\"מ", "להצניעו", "אלא", "אימא", "ע\"מ", "להוציאו", "הכא", "במאי", "עסקינן", "כשעמד"]
def words : List String := paragraph4 ++ paragraph6

def link (necessityReading necessary reversible : Bool) :=
  if necessityReading then necessary else !reversible
def continuous (originalIntent stopped : Bool) := originalIntent && !stopped

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-unspecified» then decide ((context31ap2.drop 28).take 3 = ["דאמר", "רבי", "אבין"]) else
  if p = «rav-bivi-b-abaye» then decide ((context31ap5.drop 18).take 5 = ["מתיב", "רב", "ביבי", "בר", "אביי"]) else
  false

theorem knife (r : Bool) :
    (inPassage «rabbi-avin-unspecified» = true ∧
     (context31ap3.drop 3).take 5 = ["אי", "אפשר", "להנחה", "בלא", "עקירה"] ∧
     (context31ap3.drop 23).take 4 = ["לא", "מצי", "מהדר", "לה"] ∧
     (words.drop 9).take 6 = ["המעביר", "סכין", "ברה\"ר", "וקרע", "שיראין", "בהליכתו"] ∧
     (words.drop 23).take 7 = ["הכא", "נמי", "אי", "אפשר", "להנחה", "בלא", "עקירה"] ∧
     (words.drop 37).take 4 = ["הכא", "מצי", "מהדר", "לה"]) ∧
    (link true true r ≠ link false true r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem purse (s : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (context31ap7.drop 22).take 6 = ["שלא", "היתה", "עקירה", "משעה", "ראשונה", "לכך"] ∧
     (context31ap8.drop 4).take 4 = ["אלא", "אימא", "ע\"מ", "להוציאו"] ∧
     (words.drop 44).take 5 = ["לימא", "הגבהה", "צורך", "הוצאה", "היא"] ∧
     (words.drop 52).take 8 = ["כגון", "שהגביהו", "על", "מנת", "להצניעו", "ונמלך", "עליו", "והוציאו"]) ∧
    (continuous false s = continuous true true ∧ (continuous true s ≠ continuous false s ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ReversibilityAndNecessarySteps
