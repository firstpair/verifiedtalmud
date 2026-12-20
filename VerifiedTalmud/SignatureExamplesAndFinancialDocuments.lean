import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 11a:5. Rav Pappa’s examples distinguish names in the preceding interpretation. Follow the aligned edition’s six readings, including Abbudina and bar Shibbetai separately. Verify distinct catalogue keys for the examples without identifying any actual signers. The alternative construes the last clause as financial instruments executed informally. The previous explanation used ambiguous names. Compare only the respective disqualifiers, keeping the different classes of document explicit. -/
namespace Talmud.SignatureExamplesAndFinancialDocuments
open Catalog

def words : List String := ["ואיבעית", "אימא", "סיפא", "אתאן", "לגיטי", "ממון", "והכי", "קאמר", "לא", "הוזכרו", "גיטי", "ממון", "דפסולים", "אלא", "בזמן", "שנעשו", "בהדיוט"]
def context11ap2 : List String := ["היכי", "דמי", "שמות", "מובהקין", "אמר", "רב", "פפא", "כגון", "הורמיז", "ואבודינא", "בר", "שיבתאי", "ובר", "קידרי", "ובאטי", "ונקים", "אונא"]
def context11ap4 : List String := ["הכי", "נמי", "קאמר", "בד\"א", "בשמות", "מובהקין", "אבל", "בשמות", "שאין", "מובהקין", "נעשה", "כמי", "שנעשו", "בהדיוט", "ופסולין"]


def defect (financial informal ambiguous : Bool) :=
  if financial then informal else ambiguous

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context11ap2.drop 4).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «hurmiz-gittin-example» then decide ((context11ap2.drop 8).take 1 = ["הורמיז"]) else
  if p = «abbudina-gittin-example» then decide ((context11ap2.drop 9).take 1 = ["ואבודינא"]) else
  if p = «bar-shibbetai-gittin-example» then decide ((context11ap2.drop 10).take 2 = ["בר", "שיבתאי"]) else
  if p = «bar-kidri-gittin-example» then decide ((context11ap2.drop 12).take 2 = ["ובר", "קידרי"]) else
  if p = «bati-gittin-example» then decide ((context11ap2.drop 14).take 1 = ["ובאטי"]) else
  if p = «nakim-una-gittin-example» then decide ((context11ap2.drop 15).take 2 = ["ונקים", "אונא"]) else
  false

theorem nameReading :
    (inPassage «rav-pappa» = true ∧
     inPassage «hurmiz-gittin-example» = true ∧
     inPassage «abbudina-gittin-example» = true ∧
     inPassage «bar-shibbetai-gittin-example» = true ∧
     inPassage «bar-kidri-gittin-example» = true ∧
     inPassage «bati-gittin-example» = true ∧
     inPassage «nakim-una-gittin-example» = true ∧
     (context11ap4.drop 7).take 8 = ["בשמות", "שאין", "מובהקין", "נעשה", "כמי", "שנעשו", "בהדיוט", "ופסולין"] ∧
     (words.drop 0).take 6 = ["ואיבעית", "אימא", "סיפא", "אתאן", "לגיטי", "ממון"]) ∧
    (([«hurmiz-gittin-example»,«abbudina-gittin-example»,«bar-shibbetai-gittin-example»,«bar-kidri-gittin-example»,«bati-gittin-example»,«nakim-una-gittin-example»] : List Person).Nodup ∧ defect false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem alternative (i a : Bool) :
    ((context11ap4.drop 7).take 8 = ["בשמות", "שאין", "מובהקין", "נעשה", "כמי", "שנעשו", "בהדיוט", "ופסולין"] ∧
     (words.drop 8).take 9 = ["לא", "הוזכרו", "גיטי", "ממון", "דפסולים", "אלא", "בזמן", "שנעשו", "בהדיוט"]) ∧
    (defect true i a ≠ defect false i a ↔ i ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> decide

end Talmud.SignatureExamplesAndFinancialDocuments
