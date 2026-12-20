import VerifiedTalmud.Catalog
/-! 70b:4. Compare full transfer of both candidate restrictions with Rabbi Elazar’s targeted use. Hold other barriers to teruma absent. Use the limitation concerning mourning while retaining the verbal analogy concerning circumcision. Changing mourning alone leaves the outcome fixed. -/
namespace Talmud.LimitsOfThePassoverComparison
open Catalog

def words : List String := ["אי", "מה", "פסח", "אונן", "אסור", "בו", "אף", "תרומה", "אונן", "אסור", "בה"]
def context70ap15 : List String := ["גמ׳", "תניא", "א\"ר", "אלעזר", "מנין", "לערל", "שאין", "אוכל", "בתרומה", "נאמר", "(שמות", "יב,", "מה)", "תושב", "ושכיר", "בפסח", "ונאמר", "(ויקרא", "כב,", "י)", "תושב", "ושכיר", "בתרומה", "מה", "תושב", "ושכיר", "האמור", "בפסח", "ערל", "אסור", "בו", "אף", "תושב", "ושכיר", "האמור", "בתרומה", "ערל", "אסור", "בו"]
def context70bp5 : List String := ["א\"ר", "יוסי", "בר", "חנינא", "אמר", "קרא", "(זר)", "(ויקרא", "כב,", "י)", "וכל", "זר", "זרות", "אמרתי", "לך", "ולא", "אנינות", "אימא", "ולא", "ערלות", "הא", "כתיב", "(ויקרא", "כב,", "י)", "תושב", "ושכיר"]


def excluded (uncircumcised mourning transferAll : Bool) :=
  uncircumcised || (mourning && transferAll)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((context70ap15.drop 3).take 3 = ["אלעזר", "מנין", "לערל"]) else
  if p = «rabbi-yose-b-chanina» then decide ((context70bp5.drop 1).take 3 = ["יוסי", "בר", "חנינא"]) else
  false

theorem challenge (u m : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 0).take 6 = ["אי", "מה", "פסח", "אונן", "אסור", "בו"]) ∧
    (excluded u m true ≠ excluded u m false ↔ u = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases m <;> decide

theorem targetedTransfer (u : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (context70bp5.drop 12).take 5 = ["זרות", "אמרתי", "לך", "ולא", "אנינות"] ∧
     (context70bp5.drop 25).take 2 = ["תושב", "ושכיר"] ∧
     (words.drop 6).take 5 = ["אף", "תרומה", "אונן", "אסור", "בה"]) ∧
    (excluded u false false = excluded u true false ∧ (excluded u true false = true ↔ u = true)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.LimitsOfThePassoverComparison
