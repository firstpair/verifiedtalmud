import VerifiedTalmud.Catalog
/-! 28a:2. Use two values for the inner and outer traits. Model only Gamliel’s stated exclusion, holding other qualifications fixed. Compare access under the two policies. The model leaves the actual qualities of the students unspecified. -/
namespace Talmud.TheStudyHallAfterTheGuardWasDismissed
open Catalog

def words : List String := ["תנא", "אותו", "היום", "סלקוהו", "לשומר", "הפתח", "ונתנה", "להם", "רשות", "לתלמידים", "ליכנס", "שהיה", "ר\"ג", "מכריז", "ואומר", "כל", "תלמיד", "שאין", "תוכו", "כברו", "לא", "יכנס", "לבית", "המדרש"]

abbrev formerAuthority := «rabban-gamliel»
abbrev admitted (openDoor inside outside : Bool) := openDoor || (inside == outside)

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 12).take 1 = ["ר\"ג"]) else
  false

theorem textualCase (i o : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 11).take 13 = ["שהיה", "ר\"ג", "מכריז", "ואומר", "כל", "תלמיד", "שאין", "תוכו", "כברו", "לא", "יכנס", "לבית", "המדרש"]) ∧
    (formerAuthority = «rabban-gamliel» ∧ (admitted false i o = false ↔ i ≠ o)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

theorem consequence (i o : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 3).take 8 = ["סלקוהו", "לשומר", "הפתח", "ונתנה", "להם", "רשות", "לתלמידים", "ליכנס"]) ∧
    ((admitted false i o = true → admitted true i o = true) ∧ (admitted true i o ≠ admitted false i o ↔ i ≠ o)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

end Talmud.TheStudyHallAfterTheGuardWasDismissed
