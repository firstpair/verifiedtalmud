import VerifiedTalmud.Catalog
/-! 26b:4. The proposed reading adds reproductive capacity to the other facts of this disqualification from teruma. The teaching rejects that added condition. With the other facts fixed as in the case, the readings diverge precisely when the extra condition fails. -/
namespace Talmud.TheRejectedOffspringConditionInSotah
open Catalog

def words : List String := ["ופוסל", "בתרומה", "פשיטא", "מהו", "דתימא", "(ויקרא", "כא,", "טו)", "לא", "יחלל", "זרעו", "אמר", "רחמנא", "דאית", "ליה", "זרע", "ליחלל", "דלית", "ליה", "זרע", "לא", "ליחלל", "קמ\"ל"]

abbrev proposed118 (otherwiseQualifies offspringPossible : Bool) := otherwiseQualifies && offspringPossible

theorem textualCase (q : Bool) :
    ((words.drop 3).take 2 = ["מהו", "דתימא"] ∧
     (words.drop 8).take 3 = ["לא", "יחלל", "זרעו"] ∧
     (words.drop 13).take 4 = ["דאית", "ליה", "זרע", "ליחלל"]) ∧
    (proposed118 q true = q) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (p : Bool) :
    ((words.drop 17).take 6 = ["דלית", "ליה", "זרע", "לא", "ליחלל", "קמ\"ל"]) ∧
    (proposed118 true p ≠ true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheRejectedOffspringConditionInSotah
