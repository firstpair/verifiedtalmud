import VerifiedTalmud.Catalog
/-! 5b:3–5. Abaye and Rava allow early payment. The wall does not require it. Measure time in courses laid. For each paid course the local deadline may have arrived while the overall deadline remains in the future. Use uncertainty about any duty to pay for the extra height as a separate bar to presuming prepayment. Once that bar applies, both views of ordinary debts fit the negative presumption. -/
namespace Talmud.EarlyPaymentForAWall
open Catalog

def paragraph3 : List String := ["היכי", "דמי", "אילימא", "דאמר", "ליה", "פרעתיך", "בזמני", "פשיטא", "בחזקת", "שנתן", "אלא", "לאו", "דאמר", "ליה", "פרעתיך", "בתוך", "זמני", "אלמא", "עביד", "איניש", "דפרעיה", "בתוך", "זמניה", "שאני", "הכא", "דכל", "שפא", "ושפא", "זימניה", "הוא"]
def paragraph4 : List String := ["תא", "שמע", "בחזקת", "שלא", "נתן", "עד", "שיביא", "ראיה", "שנתן"]
def paragraph5 : List String := ["היכי", "דמי", "אילימא", "דאמר", "ליה", "פרעתיך", "בזמני", "אמאי", "לא", "אלא", "לאו", "דאמר", "ליה", "פרעתיך", "בתוך", "זמני", "אלמא", "לא", "עביד", "איניש", "דפרע", "בגו", "זימניה", "שאני", "הכא", "דאמר", "מי", "יימר", "דמחייבו", "לי", "רבנן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
def context5ap7 : List String := ["גמ׳", "אמר", "ריש", "לקיש", "הקובע", "זמן", "לחבירו", "ואמר", "לו", "פרעתיך", "בתוך", "זמני", "אינו", "נאמן", "ולואי", "שיפרע", "בזמנו", "אביי", "ורבא", "דאמרי", "תרוייהו", "עביד", "איניש", "דפרע", "בגו", "זימניה", "זימנין", "דמתרמו", "ליה", "זוזי", "אמר", "איזיל", "איפרעיה"]
def context5bp2 : List String := ["תנן", "בחזקת", "שנתן", "עד", "שיביא", "ראיה", "שלא", "נתן"]
def due (byCourse : Bool) (course total : Nat) := if byCourse then course else total
def credible (uncertain prepaid : Bool) := !uncertain && prepaid
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context5ap7.drop 1).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «abaye» then decide ((context5ap7.drop 17).take 1 = ["אביי"]) else
  if p = «rava» then decide ((context5ap7.drop 18).take 1 = ["ורבא"]) else
  false

theorem textualCase (part total now : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 3 = ["פרעתיך", "בתוך", "זמני"] ∧
     (words.drop 25).take 5 = ["דכל", "שפא", "ושפא", "זימניה", "הוא"]) ∧
    (((context5ap7.drop 21).take 5 = ["עביד", "איניש", "דפרע", "בגו", "זימניה"] ∧ (context5bp2.drop 1).take 7 = ["בחזקת", "שנתן", "עד", "שיביא", "ראיה", "שלא", "נתן"]) ∧ ((due true part total ≤ now ∧ now < due false part total) ↔ part ≤ now ∧ now < total)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [due]

theorem consequence (accepts : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 32).take 7 = ["בחזקת", "שלא", "נתן", "עד", "שיביא", "ראיה", "שנתן"] ∧
     (words.drop 55).take 7 = ["אלמא", "לא", "עביד", "איניש", "דפרע", "בגו", "זימניה"] ∧
     (words.drop 65).take 5 = ["מי", "יימר", "דמחייבו", "לי", "רבנן"]) ∧
    (((context5ap7.drop 9).take 5 = ["פרעתיך", "בתוך", "זמני", "אינו", "נאמן"]) ∧ (credible true accepts = false ∧ (credible false accepts = true ↔ accepts = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases accepts <;> decide

end Talmud.EarlyPaymentForAWall
