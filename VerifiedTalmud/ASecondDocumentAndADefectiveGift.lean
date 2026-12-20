import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 89a:1–2, 89a:3–4, 89a:5, 89a:9–10. Take the purported betrothal as mistaken. Distinguish a document actually delivered from one required by the penalty for the completed offense in the first case. In the initial ruling make each ancillary entitlement conditional on the settlement. Removing the settlement blocks a claim even if its other conditions hold. Compare the rejected defense of prior possession with recovery of the entire sum received. In the exchange following Rav Natan son of Rabbi Oshaya and Rav Ḥisda, distinguish a checkable bitter cucumber from the ordinary inadvertent case. Record only the need for another separation. -/
namespace Talmud.ASecondDocumentAndADefectiveGift
open Catalog

def paragraph1 : List String := ["שנתן", "לה", "אחרון", "גט", "לא", "פסלה", "מן", "הכהונה", "מכלל", "דלא", "בעיא", "גט", "דאי", "בעיא", "גט", "אמאי", "לא", "פסלה", "מן", "הכהונה", "אלא", "סיפא", "אמרי", "קידושי", "טעות", "הוו"]
def paragraph2 : List String := ["רישא", "נמי", "אמרי", "נישואי", "טעות", "הוו", "קנסוה", "רבנן", "סיפא", "נמי", "ליקנסוה", "רישא", "דעבדא", "איסורא", "קנסוה", "סיפא", "דלא", "עבדא", "איסורא", "לא", "קנסוה", "רבנן:"]
def paragraph3 : List String := ["אין", "לה", "כתובה:", "מאי", "טעמא", "תקינו", "לה", "רבנן", "כתובה", "כדי", "שלא", "תהא", "קלה", "בעיניו", "להוציאה", "הא", "תהא", "קלה", "בעיניו", "להוציאה:"]
def paragraph4 : List String := ["אין", "לה", "פירות", "ולא", "מזונות", "ולא", "בלאות:", "תנאי", "כתובה", "ככתובה", "דמי:"]
def paragraph5 : List String := ["נטלה", "מזה", "ומזה:", "פשיטא", "מהו", "דתימא", "כיון", "דתפשה", "לא", "מפקינן", "מינה", "קמ\"ל:"]
def paragraph9 : List String := ["ורמי", "שוגג", "אשוגג", "הכא", "קתני", "בשוגג", "תרומתו", "תרומה", "התם", "קתני", "תרומה", "ויחזור", "ויתרום"]
def paragraph10 : List String := ["התם", "שוגג", "קרוב", "למזיד", "דאיבעי", "ליה", "למיטעמיה"]
def context88bp18 : List String := ["הא", "מדקתני", "סיפא", "אע\"פ"]
def context89ap7 : List String := ["רב", "נתן", "ברבי", "אושעיא", "אמר", "לא", "עשה", "ולא", "כלום", "לתקן", "את", "השירים", "אבל", "תרומה", "הוי", "רב", "חסדא", "לא", "אמר", "כרב", "נתן", "בר'", "אושעיא", "דאי", "אמרת", "הוי", "תרומה", "זימנין", "דפשע", "ולא", "מפריש"]
def context89ap8 : List String := ["מאי", "שנא", "מהא", "דתנן", "התורם", "קישות", "ונמצאת", "מרה", "אבטיח", "ונמצאת", "סרוח", "תרומה", "ויחזור", "ויתרום", "שוגג", "אמזיד", "קרמית", "שוגג", "לא", "עבד", "איסורא", "מזיד", "קעבד", "איסורא"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph9 ++ paragraph10

def requireAgain (deliberate couldTest : Bool) := deliberate || couldTest

def inPassage (p : Person) : Bool :=
  if p = «rav-natan-b-oshaya» then decide ((context89ap7.drop 0).take 4 = ["רב", "נתן", "ברבי", "אושעיא"]) else
  if p = «rav-chisda» then decide ((context89ap7.drop 15).take 2 = ["רב", "חסדא"]) else
  false

theorem mistakenBetrothal (givenDoc offense : Bool) :
    ((context88bp18.drop 0).take 4 = ["הא", "מדקתני", "סיפא", "אע\"פ"] ∧
     (words.drop 4).take 4 = ["לא", "פסלה", "מן", "הכהונה"] ∧
     (words.drop 41).take 7 = ["סיפא", "דלא", "עבדא", "איסורא", "לא", "קנסוה", "רבנן:"]) ∧
    ((givenDoc && offense) ≠ givenDoc ↔ givenDoc = true ∧ offense = false) := by
  refine ⟨by decide, ?_⟩
  cases givenDoc <;> cases offense <;> decide

theorem ancillaryTerms (settled otherwiseDue : Bool) :
    ((words.drop 57).take 6 = ["כדי", "שלא", "תהא", "קלה", "בעיניו", "להוציאה"] ∧
     (words.drop 75).take 4 = ["תנאי", "כתובה", "ככתובה", "דמי:"]) ∧
    ((settled && otherwiseDue) ≠ otherwiseDue ↔ settled = false ∧ otherwiseDue = true) := by
  refine ⟨by decide, ?_⟩
  cases settled <;> cases otherwiseDue <;> decide

theorem alreadyReceived (n : Nat) :
    ((words.drop 85).take 6 = ["כיון", "דתפשה", "לא", "מפקינן", "מינה", "קמ\"ל:"]) ∧
    (n - n ≠ n ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem avoidableError (couldTest : Bool) :
    (inPassage «rav-natan-b-oshaya» = true ∧
     inPassage «rav-chisda» = true ∧
     (context89ap8.drop 5).take 3 = ["קישות", "ונמצאת", "מרה"] ∧
     (words.drop 96).take 3 = ["בשוגג", "תרומתו", "תרומה"] ∧
     (words.drop 108).take 3 = ["דאיבעי", "ליה", "למיטעמיה"]) ∧
    (requireAgain false couldTest ≠ requireAgain false false ↔ couldTest = true) := by
  refine ⟨by decide, ?_⟩
  cases couldTest <;> decide

end Talmud.ASecondDocumentAndADefectiveGift
