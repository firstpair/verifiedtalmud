import VerifiedTalmud.Catalog
/-! 85b:17. Extract the list between the inclusion formula and the following question. Model the limiting citation as restricting these four additions to their attached state. The predicate ranges over additions only. -/
namespace Talmud.FourAttachedPartsAndTheLimitingVerse
open Catalog

def words : List String := ["גמ׳", "ת\"ר", "(ויקרא", "א,", "ט)", "והקטיר", "הכהן", "את", "הכל", "המזבחה", "לרבות", "העצמות", "והגידים", "והקרנים", "והטלפים", "יכול", "אפילו", "פרשו", "תלמוד", "לומר", "ועשית", "עולותיך", "הבשר", "והדם"]

abbrev extras69 := (words.drop (words.idxOf "לרבות" + 1)).takeWhile (fun x => x != "יכול")
abbrev offered69 (part : String) (attached : Bool) := extras69.contains part && attached

theorem textualCase  :
    ((words.drop 7).take 8 = ["את", "הכל", "המזבחה", "לרבות", "העצמות", "והגידים", "והקרנים", "והטלפים"]) ∧
    (extras69 = ["העצמות","והגידים","והקרנים","והטלפים"] ∧ extras69.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 15).take 3 = ["יכול", "אפילו", "פרשו"] ∧
     (words.drop 20).take 4 = ["ועשית", "עולותיך", "הבשר", "והדם"]) ∧
    ((extras69.filter (fun p => offered69 p a)).length = if a then 4 else 0) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FourAttachedPartsAndTheLimitingVerse
