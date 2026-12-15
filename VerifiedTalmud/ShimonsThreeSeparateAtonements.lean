import VerifiedTalmud.Catalog
/-! 10a:18–20. Index cases by the occasion to which Shimon assigns them. The two scriptural arguments exclude opposite directions of overlap. Record the exclusivity proposed here. The applicability of the annual verse itself is challenged in the next paragraph. -/
namespace Talmud.ShimonsThreeSeparateAtonements
open Catalog

def paragraph18 : List String := ["היה", "ר'", "שמעון", "אומר", "שעירי", "ראשי", "חדשים", "מכפרין", "על", "טהור", "שאכל", "את", "הטמא", "כו':"]
def paragraph19 : List String := ["בשלמא", "דראשי", "חדשים", "לא", "מכפרי", "אדרגלים", "דאמר", "קרא", "עון", "עון", "אחד", "הוא", "נושא", "ואינו", "נושא", "שני", "עונות", "אלא", "דרגלים", "ניכפרו", "אדראשי", "חדשים", "אמר", "קרא", "אותה", "אותה", "נושא", "עון", "ואין", "אחר", "נושא", "עון"]
def paragraph20 : List String := ["בשלמא", "דרגלים", "לא", "מכפרין", "אדיום", "הכפורים", "דאמר", "קרא", "אחת", "בשנה", "כפרה", "זו", "לא", "תהא", "אלא", "אחת", "בשנה", "אלא", "דיום", "הכפורים", "ניכפרו", "אדרגלים", "אמר", "קרא", "אחת", "כפרה", "אחת", "מכפר", "ואינו", "מכפר", "שתי", "כפרות"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev teacher := «shimon-bar-yochai»
inductive Occasion where | month | festival | annual deriving DecidableEq
open Occasion
abbrev covers (offering caseOf : Occasion) := offering = caseOf

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 2 = ["ר'", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 13 = ["היה", "ר'", "שמעון", "אומר", "שעירי", "ראשי", "חדשים", "מכפרין", "על", "טהור", "שאכל", "את", "הטמא"] ∧
     (words.drop 23).take 8 = ["עון", "אחד", "הוא", "נושא", "ואינו", "נושא", "שני", "עונות"] ∧
     (words.drop 39).take 7 = ["אותה", "נושא", "עון", "ואין", "אחר", "נושא", "עון"]) ∧
    (teacher = «shimon-bar-yochai» ∧ covers month month ∧ ¬ covers month festival ∧ ¬ covers festival month) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 56).take 7 = ["כפרה", "זו", "לא", "תהא", "אלא", "אחת", "בשנה"] ∧
     (words.drop 71).take 7 = ["כפרה", "אחת", "מכפר", "ואינו", "מכפר", "שתי", "כפרות"]) ∧
    (¬ covers festival annual ∧ ¬ covers annual festival ∧ ∀ x : Occasion, covers x x) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, by decide, fun _ => rfl⟩

end Talmud.ShimonsThreeSeparateAtonements
