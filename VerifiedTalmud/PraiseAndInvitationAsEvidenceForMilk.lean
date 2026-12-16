import VerifiedTalmud.Catalog
/-! 6b:18. The argument assumes that praise of the land’s produce and an invitation to consume it each imply permission. The flags select which of these premises to apply. Compare the Exodus praise alone with the invitation in Isaiah alone, keeping the proposed status of milk fixed. -/
namespace Talmud.PraiseAndInvitationAsEvidenceForMilk
open Catalog

def words : List String := ["ואיבעית", "אימא", "מהכא", "(שמות", "ג,", "ח)", "ארץ", "זבת", "חלב", "ודבש", "ואי", "לא", "דשרי", "משתבח", "לן", "קרא", "במידי", "דלא", "חזי", "ואב\"א", "מהכא", "(ישעיהו", "נה,", "א)", "לכו", "שברו", "ואכלו", "ולכו", "שברו", "בלא", "כסף", "ובלא", "מחיר", "יין", "וחלב"]

abbrev accepts111 (praise invitation permitted : Bool) := (!praise || permitted) && (!invitation || permitted)

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 21).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (p i : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 6).take 4 = ["ארץ", "זבת", "חלב", "ודבש"] ∧
     (words.drop 10).take 9 = ["ואי", "לא", "דשרי", "משתבח", "לן", "קרא", "במידי", "דלא", "חזי"] ∧
     (words.drop 24).take 3 = ["לכו", "שברו", "ואכלו"] ∧
     (words.drop 33).take 2 = ["יין", "וחלב"]) ∧
    (accepts111 p i false = true ↔ p = false ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

theorem consequence (m : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 6).take 4 = ["ארץ", "זבת", "חלב", "ודבש"] ∧
     (words.drop 24).take 3 = ["לכו", "שברו", "ואכלו"] ∧
     (words.drop 33).take 2 = ["יין", "וחלב"]) ∧
    (accepts111 true false m = accepts111 false true m ∧ accepts111 true false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PraiseAndInvitationAsEvidenceForMilk
