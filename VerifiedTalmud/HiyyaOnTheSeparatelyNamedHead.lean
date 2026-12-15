import VerifiedTalmud.Catalog
/-! 27a:14–17. Model the initial restriction to pieces included in skinning. Rabbi Hiyya’s additional wording reaches the head outside that class. Reconstruct the textual inference conditional on the anatomical connection given in the aligned explanation. -/
namespace Talmud.HiyyaOnTheSeparatelyNamedHead
open Catalog

def paragraph14 : List String := ["ותנא", "מייתי", "לה", "מהכא", "דתניא", "ר'", "חייא", "אמר", "מנין", "לשחיטה", "מן", "הצואר", "שנאמר", "(ויקרא", "א,", "ח)", "וערכו", "בני", "אהרן", "הכהנים", "את", "הנתחים"]
def paragraph15 : List String := ["שאין", "ת\"ל", "את", "הראש", "ואת", "הפדר", "מה", "ת\"ל", "את", "הראש", "ואת", "הפדר", "והלא", "ראש", "ופדר", "בכלל", "כל", "הנתחי'", "היו", "למה", "יצאו", "לפי", "שנאמר", "(ויקרא", "א,", "ו)", "והפשיט", "את", "העולה", "ונתח", "אין", "לי", "אלא", "נתחים", "שישנן", "בכלל", "הפשטה", "מנין", "לרבות", "את", "הראש", "שכבר", "הותז", "תלמוד", "לומר", "(ויקרא", "א,", "יב)", "את", "ראשו", "ואת", "פדרו", "וערך"]
def paragraph16 : List String := ["מדקאמר", "את", "הראש", "שכבר", "הותז", "מכלל", "דשחיטה", "מן", "הצואר"]
def paragraph17 : List String := ["ותנא", "פתח", "בראש", "ופדר", "ומסיים", "בראשו", "ופדרו", "הכי", "קאמר", "מנין", "לרבות", "את", "הראש", "שכבר", "הותז", "ת\"ל", "(ויקרא", "א,", "ח)", "את", "הראש", "ואת", "הפדר"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev included (skinned explicitMention : Bool) := skinned || explicitMention
abbrev neckInference (headSeparated neckConnects : Bool) := headSeparated && neckConnects

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 5).take 2 = ["ר'", "חייא"]) else
  if p = «aaron» then decide ((words.drop 18).take 1 = ["אהרן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 16).take 6 = ["וערכו", "בני", "אהרן", "הכהנים", "את", "הנתחים"] ∧
     (words.drop 52).take 7 = ["אין", "לי", "אלא", "נתחים", "שישנן", "בכלל", "הפשטה"] ∧
     (words.drop 59).take 6 = ["מנין", "לרבות", "את", "הראש", "שכבר", "הותז"]) ∧
    (included s true ≠ included s false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 75).take 9 = ["מדקאמר", "את", "הראש", "שכבר", "הותז", "מכלל", "דשחיטה", "מן", "הצואר"]) ∧
    (neckInference true n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.HiyyaOnTheSeparatelyNamedHead
