import VerifiedTalmud.Catalog
/-! 35a:7–10. The verbal analogy requires an existing monetary entitlement. Knowledge alone cannot supply one. Assume a qualifying monetary claim. The witness must possess the knowledge before the oath, excluding a prospective demand. -/
namespace Talmud.AClaimAndPriorKnowledge
open Catalog

def paragraph7 : List String := ["גמ׳", "ת\"ר", "משביעני", "עליכם", "אם", "לא", "תבואו", "ותעידוני", "שאמר", "איש", "פלוני", "ליתן", "לי", "מאתים", "זוז", "ולא", "נתן", "יכול", "יהו", "חייבין", "ת\"ל", "(ויקרא", "ה,", "כא)", "תחטא", "תחטא", "לגזירה", "שוה"]
def paragraph8 : List String := ["נאמר", "כאן", "תחטא", "ונאמר", "להלן", "תחטא", "מה", "להלן", "בתביעת", "ממון", "ויש", "לו", "אף", "כאן", "בתביעת", "ממון", "ויש", "לו:"]
def paragraph9 : List String := ["משביע", "אני", "עליכם", "כשתדעו", "לי", "עדות", "כו':"]
def paragraph10 : List String := ["ת\"ר", "משביע", "אני", "עליכם", "כשתדעו", "לי", "עדות", "שתבואו", "ותעידוני", "יכול", "יהו", "חייבין", "ת\"ל", "(ויקרא", "ה,", "א)", "ושמעה", "קול", "אלה", "והוא", "עד", "או", "ראה", "או", "ידע", "מי", "שקדמה", "עדות", "לשבועה", "ולא", "שקדמה", "שבועה", "לעדות:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev oath294 (claim : Bool) (knowledge oath : Nat) := claim = true ∧ knowledge < oath

theorem textualCase  :
    ((words.drop 8).take 9 = ["שאמר", "איש", "פלוני", "ליתן", "לי", "מאתים", "זוז", "ולא", "נתן"] ∧
     (words.drop 40).take 6 = ["אף", "כאן", "בתביעת", "ממון", "ויש", "לו:"]) ∧
    (∀ k o, ¬ oath294 false k o) := by
  refine ⟨by decide, ?_⟩
  simp [oath294]

theorem consequence (k o : Nat) :
    ((words.drop 78).take 8 = ["מי", "שקדמה", "עדות", "לשבועה", "ולא", "שקדמה", "שבועה", "לעדות:"]) ∧
    (oath294 true k o ↔ k + 1 ≤ o) := by
  refine ⟨by decide, ?_⟩
  simp [oath294] <;> omega

end Talmud.AClaimAndPriorKnowledge
