import VerifiedTalmud.Catalog
/-! 10b:1, 10b:7. When the two produce lots have different underlying liability, exchanging the source and target does not remove the mismatch that makes a rabbinic extension problematic. In the answer concerning the Nicanor Gate, the chamber and gate may be covered by one rabbinic decree. Distinguish this from imposing a second decree on account of the first. -/
namespace Talmud.ConfusingObligationsAndTheGate
open Catalog

def paragraph1 : List String := ["דילמא", "אתי", "לאפרושי", "מן", "החיוב", "על", "הפטור", "ומן", "הפטור", "על", "החיוב"]
def paragraph7 : List String := ["מאן", "תנא", "להא", "דתנו", "רבנן"]

def words : List String := paragraph1 ++ paragraph7
def context10ap17 : List String := ["וכי", "תימא", "מדרבנן", "בשלמא", "עירוב", "ומזוזה", "איכא", "למימר", "מדרבנן", "אלא", "מעשר", "מי", "איכא", "למימר", "מדרבנן"]
def context10bp6 : List String := ["ולשכה", "טעמא", "לחוד", "רבנן", "סברי", "דירה", "בעל", "כרחה", "שמה", "דירה", "ורבי", "יהודה", "סבר", "דירה", "בעל", "כרחה", "לא", "שמה", "דירה", "ומדרבנן", "הוא", "דתקינו", "לה", "שלא", "יאמרו", "כהן", "גדול", "חבוש", "בבית", "האסורין"]
def context11ap1 : List String := ["כל", "השערים", "שהיו", "שם", "לא", "היה", "להם", "מזוזה", "חוץ", "משער", "ניקנור", "שלפנים", "ממנו", "לשכת", "פרהדרין"]
def context11ap2 : List String := ["לימא", "רבנן", "היא", "ולא", "ר'", "יהודה", "דאי", "ר'", "יהודה", "היא", "גופה", "גזירה", "ואנן", "ניקום", "ונגזור", "גזירה", "לגזירה", "אפילו", "תימא", "ר'", "יהודה", "כולה", "חדא", "גזירה", "היא"]
def mismatched (fromDue forDue : Bool) := fromDue != forDue
def layers (chamber gate shared : Bool) :=
  (if chamber then 1 else 0) + if gate && !(shared && chamber) then 1 else 0
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context10bp6.drop 10).take 3 = ["ורבי", "יהודה", "סבר"]) else
  false

theorem tithes (a b : Bool) :
    ((words.drop 3).take 8 = ["מן", "החיוב", "על", "הפטור", "ומן", "הפטור", "על", "החיוב"]) ∧
    (((context10ap17.drop 9).take 6 = ["אלא", "מעשר", "מי", "איכא", "למימר", "מדרבנן"]) ∧ (mismatched a b = mismatched b a ∧ (mismatched a b = true ↔ a ≠ b))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem oneDecree  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 5 = ["מאן", "תנא", "להא", "דתנו", "רבנן"]) ∧
    (((context11ap1.drop 8).take 3 = ["חוץ", "משער", "ניקנור"] ∧ (context11ap2.drop 21).take 4 = ["כולה", "חדא", "גזירה", "היא"]) ∧ (layers true true true = 1 ∧ layers true true false = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConfusingObligationsAndTheGate
