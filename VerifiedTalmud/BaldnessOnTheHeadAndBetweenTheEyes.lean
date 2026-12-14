import VerifiedTalmud.Catalog
/-! 20a:12–14. “Baldness” (Leviticus 21:5) makes him liable for each patch, so the count of lashes equals the count of patches; four or five patches are the baraita’s case. The first flag marks a priest, the second the verbal analogy from “baldness” to “baldness”. Priests are bound by the verse; Israelites through the analogy. The paragraph names no one. -/
namespace Talmud.BaldnessOnTheHeadAndBetweenTheEyes
open Catalog

def paragraph12 : List String := ["גמ׳", "תנו", "רבנן", "(ויקרא", "כא,", "ה)", "לא", "יקרחו", "יכול", "אפילו", "קרח", "ארבע", "וחמש", "קריחות", "לא", "יהא", "חייב", "אלא", "אחת", "תלמוד", "לומר", "קרחה", "לחייב", "על", "כל", "קרחה", "וקרחה", "בראשם", "מה", "תלמוד", "לומר", "לפי", "שנאמר", "(דברים", "יד,", "א)", "לא", "תתגודדו", "ולא", "תשימו", "קרחה", "בין", "עיניכם", "למת", "יכול", "לא", "יהא", "חייב", "אלא", "על", "בין", "העינים", "בלבד", "מנין", "לרבות", "כל", "הראש", "תלמוד", "לומר", "בראשם", "לרבות", "כל", "הראש"]
def paragraph13 : List String := ["ואין", "לי", "אלא", "בכהנים", "שריבה", "בהן", "הכתוב", "מצות", "יתירות", "ישראל", "מנין"]
def paragraph14 : List String := ["נאמר", "כאן", "קרחה", "ונאמר", "להלן", "קרחה", "מה", "להלן", "חייב", "על", "כל", "קרחה", "וקרחה", "וחייב", "על", "הראש", "כבין", "העינים", "אף", "כאן", "חייב", "על", "כל", "קרחה", "וקרחה", "וחייב", "על", "הראש", "כבין", "העינים", "ומה", "להלן", "על", "מת", "אף", "כאן", "על", "מת"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev lashes (baldPatches : Nat) : Nat := baldPatches
abbrev applies (priest byAnalogy : Bool) : Bool := priest || byAnalogy

theorem textualCase (n : Nat) :
    ((words.drop 22).take 5 = ["לחייב", "על", "כל", "קרחה", "וקרחה"]) ∧
    (lashes n = n ∧ lashes 5 = 5) := by
  refine ⟨by decide, ?_⟩
  simp [lashes]

theorem consequence (p a : Bool) :
    ((words.drop 74).take 6 = ["נאמר", "כאן", "קרחה", "ונאמר", "להלן", "קרחה"]) ∧
    (applies p a = true ↔ (p = true ∨ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.BaldnessOnTheHeadAndBetweenTheEyes
