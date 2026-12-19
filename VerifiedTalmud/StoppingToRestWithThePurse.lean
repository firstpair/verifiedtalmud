import VerifiedTalmud.Catalog
/-! 31a:8–9. Rav Simon reports through Rabbi Ami from Rabbi Yoḥanan that a change of mind by itself lacks a lifting for removal. A fresh start after rest supplies one, assuming intent to carry on resumption. In the proposed answer to Rav Beivai bar Abaye, theft occurs at lifting. Adjusting the load belongs to normal travel. Rest alone ends the first act in this comparison, leaving separate civil liability. The following objection tests this answer. -/
namespace Talmud.StoppingToRestWithThePurse
open Catalog

def paragraph8 : List String := ["לא", "תימא", "ע\"מ", "להצניעו", "אלא", "אימא", "ע\"מ", "להוציאו", "הכא", "במאי", "עסקינן", "כשעמד"]
def paragraph9 : List String := ["עמד", "למאי", "אי", "לכתף", "אורחיה", "הוא", "אלא", "בעומד", "לפוש", "אבל", "לכתף", "מאי"]

def words : List String := paragraph8 ++ paragraph9
def context31ap5 : List String := ["גופא", "אמר", "רבי", "אבין", "הזורק", "חץ", "מתחלת", "ארבע", "לסוף", "ארבע", "וקרע", "שיראין", "בהליכתו", "פטור", "שעקירה", "צורך", "הנחה", "היא", "מתיב", "רב", "ביבי", "בר", "אביי", "הגונב", "כיס", "בשבת", "חייב", "שכבר", "נתחייב", "בגניבה", "קודם", "שיבא", "לידי", "איסור", "סקילה", "היה", "מגרר", "ויוצא", "מגרר", "ויוצא", "פטור", "שהרי", "איסור", "שבת", "וגניבה", "באין", "כאחד"]
def context31ap7 : List String := ["וכי", "האי", "גוונא", "מי", "חייב", "והאמר", "רב", "סימון", "אמר", "רבי", "אמי", "אמר", "רבי", "יוחנן", "המפנה", "חפצים", "מזוית", "לזוית", "ונמלך", "עליהם", "והוציאן", "פטור", "שלא", "היתה", "עקירה", "משעה", "ראשונה", "לכך"]
def context31bp1 : List String := ["פטור", "אדתני", "היה", "מגרר", "ויוצא", "מגרר", "ויוצא", "פטור", "נפלוג", "וניתני", "בדידה", "במה", "דברי'", "אמורים", "בעומד", "לפוש", "אבל", "לכתף", "פטור"]
inductive Stop where
  | none | adjust | rest
  deriving DecidableEq
def carrying (planned : Bool) (s : Stop) := planned || s == .rest
def separateLiability (planned : Bool) (s : Stop) := !carrying planned s || s == .rest
def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((context31ap5.drop 19).take 4 = ["רב", "ביבי", "בר", "אביי"]) else
  if p = «rabbi-simon» then decide ((context31ap7.drop 6).take 2 = ["רב", "סימון"]) else
  if p = «rabbi-ammi» then decide ((context31ap7.drop 9).take 2 = ["רבי", "אמי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context31ap7.drop 12).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (planned : Bool) :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 8 = ["לא", "תימא", "ע\"מ", "להצניעו", "אלא", "אימא", "ע\"מ", "להוציאו"] ∧
     (words.drop 11).take 1 = ["כשעמד"]) ∧
    (((context31ap7.drop 21).take 7 = ["פטור", "שלא", "היתה", "עקירה", "משעה", "ראשונה", "לכך"]) ∧ (carrying planned .none ≠ carrying planned .rest ↔ planned = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases planned <;> decide

theorem consequence (s : Stop) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 14).take 10 = ["אי", "לכתף", "אורחיה", "הוא", "אלא", "בעומד", "לפוש", "אבל", "לכתף", "מאי"]) ∧
    (((context31ap5.drop 27).take 8 = ["שכבר", "נתחייב", "בגניבה", "קודם", "שיבא", "לידי", "איסור", "סקילה"] ∧ (context31bp1.drop 14).take 5 = ["בעומד", "לפוש", "אבל", "לכתף", "פטור"]) ∧ (separateLiability true s = true ↔ s = .rest)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StoppingToRestWithThePurse
