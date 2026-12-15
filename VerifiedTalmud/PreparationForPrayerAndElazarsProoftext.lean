import VerifiedTalmud.Catalog
/-! 30b:14–15. Represent focusing the heart as the intended preparation during the wait, before beginning prayer. Elazar proposes a verse in First Samuel. Treat gravity as the entry condition and the hour as a reported practice without assuming it always produces focus. -/
namespace Talmud.PreparationForPrayerAndElazarsProoftext
open Catalog

def paragraph14 : List String := ["מתני׳", "אין", "עומדין", "להתפלל", "אלא", "מתוך", "כובד", "ראש", "חסידים", "הראשונים", "היו", "שוהין", "שעה", "אחת", "ומתפללין", "כדי", "שיכוונו", "לבם", "לאביהם", "שבשמים", "אפי'", "המלך", "שואל", "בשלומו", "לא", "ישיבנו", "ואפי'", "נחש", "כרוך", "על", "עקבו", "לא", "יפסיק:"]
def paragraph15 : List String := ["גמ׳", "מנא", "ה\"מ", "א\"ר", "אלעזר", "דאמר", "קרא", "(שמואל", "א", "א,", "י)", "והיא", "מרת", "נפש"]

def words : List String := paragraph14 ++ paragraph15
abbrev proposedSource := («rabbi-elazar-b-pedat»,«samuel-(prophet)»)
abbrev satisfies (gravity waited insistOnWait : Bool) := gravity && (!insistOnWait || waited)
inductive Action where | wait | focus | pray deriving DecidableEq
abbrev practice := [Action.wait,.focus,.pray]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 37).take 1 = ["אלעזר"]) else
  if p = «samuel-(prophet)» then decide ((words.drop 40).take 1 = ["(שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     (words.drop 8).take 10 = ["חסידים", "הראשונים", "היו", "שוהין", "שעה", "אחת", "ומתפללין", "כדי", "שיכוונו", "לבם"]) ∧
    (practice.idxOf .wait < practice.idxOf .pray ∧ practice.idxOf .focus < practice.idxOf .pray) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g w : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     (words.drop 1).take 7 = ["אין", "עומדין", "להתפלל", "אלא", "מתוך", "כובד", "ראש"] ∧
     (words.drop 36).take 11 = ["א\"ר", "אלעזר", "דאמר", "קרא", "(שמואל", "א", "א,", "י)", "והיא", "מרת", "נפש"]) ∧
    (proposedSource = («rabbi-elazar-b-pedat»,«samuel-(prophet)») ∧ (satisfies g w false ≠ satisfies g w true ↔ g = true ∧ w = false)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases w <;> decide

end Talmud.PreparationForPrayerAndElazarsProoftext
