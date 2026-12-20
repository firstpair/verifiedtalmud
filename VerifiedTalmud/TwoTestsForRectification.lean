import VerifiedTalmud.Catalog
/-! 15a:14, 15a:15, 15a:16. In Rav Pappa’s exchange with Rava, separate a merely additional command from one directed at remedying a violation. Assume all the other conditions for liability and use the cancellation test for the latter. Rava and Ravin’s report of Rabbi Yoḥanan leave performance available. With cancellation as the criterion, pending and performed cases agree and neither incurs lashes. Read the continuation’s correction according to Rabbi Yoḥanan alongside the alternative. The sole disagreement occurs when the duty is still open but the time for immediate compliance has passed. -/
namespace Talmud.TwoTestsForRectification
open Catalog

def paragraph14 : List String := ["אי", "הכי", "לאו", "שניתק", "לעשה", "נמי", "לימא", "משום", "דכתב", "ביה", "רחמנא", "עשה", "יתירא", "מגרע", "גרע", "א\"ל", "ההוא", "לנתוקי", "לאו", "הוא", "דאתא"]
def paragraph15 : List String := ["הניחא", "למאן", "דאמר", "ביטלו", "ולא", "ביטלו"]
def paragraph16 : List String := ["אלא", "למאן", "דאמר", "קיימו", "ולא", "קיימו", "מאי", "איכא", "למימר"]
def context15ap13 : List String := ["א\"ל", "רב", "פפא", "לרבא", "והא", "לא", "דמי", "לאויה", "ללאו", "דחסימה", "א\"ל", "משום", "דכתב", "ביה", "רחמנא", "עשה", "יתירא", "מגרע", "גרע"]
def context15ap12 : List String := ["אלא", "אמר", "רבא", "כל", "ימיו", "בעמוד", "והחזר", "וכן", "כי", "אתא", "רבין", "א\"ר", "יוחנן", "כל", "ימיו", "בעמוד", "והחזר"]
def context15bp1 : List String := ["מידי", "הוא", "טעמא", "אלא", "לרבי", "יוחנן", "האמר", "ליה", "רבי", "יוחנן", "לתנא", "תני", "בטלו", "חייב", "ולא", "בטלו", "פטור"]
def context15bp3 : List String := ["א\"ל", "מאי", "קא", "אמרת", "קיים", "פטור", "לא", "קיים", "חייב", "ביטל", "חייב", "לא", "ביטל", "פטור", "תני", "ביטלו", "ולא", "ביטלו", "ורבי", "שמעון", "בן", "לקיש", "אומר", "קיימו", "ולא", "קיימו"]
def words : List String := paragraph14 ++ paragraph15 ++ paragraph16

inductive Stage where
  | done | pending | blocked
  deriving DecidableEq
def byCancellation (s : Stage) := s == .blocked
def byOmission (s : Stage) := s != .done
def charge (corrective : Bool) (s : Stage) := !corrective || byCancellation s

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context15ap13.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((context15ap13.drop 3).take 1 = ["לרבא"]) else
  if p = «ravin» then decide ((context15ap12.drop 8).take 3 = ["כי", "אתא", "רבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context15ap12.drop 12).take 3 = ["יוחנן", "כל", "ימיו"]) else
  false

theorem roleOfCommand (s : Stage) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 4 = ["לאו", "שניתק", "לעשה", "נמי"] ∧
     (words.drop 16).take 5 = ["ההוא", "לנתוקי", "לאו", "הוא", "דאתא"]) ∧
    (charge false s ≠ charge true s ↔ s ≠ .blocked) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem openRemedy :
    (inPassage «rava» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 6 = ["הניחא", "למאן", "דאמר", "ביטלו", "ולא", "ביטלו"]) ∧
    (byCancellation .pending = byCancellation .done ∧ byCancellation .pending ≠ byCancellation .blocked) := by
  refine ⟨by decide, ?_⟩
  decide

theorem disagreement (s : Stage) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context15bp1.drop 11).take 6 = ["תני", "בטלו", "חייב", "ולא", "בטלו", "פטור"] ∧
     (context15bp3.drop 18).take 8 = ["ורבי", "שמעון", "בן", "לקיש", "אומר", "קיימו", "ולא", "קיימו"] ∧
     (words.drop 27).take 9 = ["אלא", "למאן", "דאמר", "קיימו", "ולא", "קיימו", "מאי", "איכא", "למימר"]) ∧
    (byOmission s ≠ byCancellation s ↔ s = .pending) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoTestsForRectification
