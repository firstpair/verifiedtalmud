import VerifiedTalmud.Catalog
/-! 159a:12. Limit the comparison to a grandson challenging his father’s earlier sale. The proposed argument from replacement of ancestors is needed for a direct claim that bypasses the parent. The objection identifies the father’s heirs as grandchildren. Reading them as brothers supplies a case without that generational step and defeats this particular inference. -/
namespace Talmud.BlessingOrDirectSuccession
open Catalog

def words : List String := ["ומי", "מצית", "אמרת", "בברכה", "כתיב"]
def context159ap2 : List String := ["ומאי", "קושיא", "דלמא", "מצי", "אמר", "מכח", "אבוה", "דאבא", "קאתינא", "תדע", "דכתיב", "(תהלים", "מה,", "יז)", "תחת", "אבותיך", "יהיו", "בניך", "תשיתמו", "לשרים", "בכל", "הארץ"]
def context159ap11 : List String := ["אלא", "לעולם", "כדאמרינן", "מעיקרא", "ודקא", "קשיא", "לך", "תחת", "אבותיך", "יהיו", "בניך", "ההוא", "בברכה", "כתיב"]
def context159bp1 : List String := ["אבל", "לענין", "דינא", "לא"]
def context159bp4 : List String := ["לא", "יורשי", "האב", "אחיו", "מורישיו", "אחי", "דאבוה"]


def needsVerse (grandchildren throughParent : Bool) := grandchildren && !throughParent

theorem twoReadings (viaParent : Bool) :
    ((context159ap2.drop 5).take 4 = ["מכח", "אבוה", "דאבא", "קאתינא"] ∧
     (context159ap11.drop 7).take 7 = ["תחת", "אבותיך", "יהיו", "בניך", "ההוא", "בברכה", "כתיב"] ∧
     (words.drop 0).take 5 = ["ומי", "מצית", "אמרת", "בברכה", "כתיב"]) ∧
    ((needsVerse true viaParent = true ↔ viaParent = false)) := by
  refine ⟨by decide, ?_⟩
  cases viaParent <;> decide

theorem otherHeirs (viaParent : Bool) :
    ((context159bp1.drop 0).take 4 = ["אבל", "לענין", "דינא", "לא"] ∧
     (context159bp4.drop 0).take 4 = ["לא", "יורשי", "האב", "אחיו"] ∧
     (words.drop 3).take 2 = ["בברכה", "כתיב"]) ∧
    (needsVerse false viaParent = false ∧ needsVerse true false = true) := by
  refine ⟨by decide, ?_⟩
  cases viaParent <;> decide

end Talmud.BlessingOrDirectSuccession
