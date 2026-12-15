import VerifiedTalmud.Catalog
/-! 56b:3. The documents are sold as wrapping material. Compare the teaching with Rav Kahana’s proposed small-value exclusion. Test the independent exclusion under either treatment of perutot. -/
namespace Talmud.PaperForThePerfumer
open Catalog

def words : List String := ["מכאן", "אמרו", "המוכר", "שטרותיו", "לבשם", "יש", "להם", "אונאה", "פשיטא", "לאפוקי", "מדרב", "כהנא", "דאמר", "אין", "אונאה", "לפרוטות", "קמ\"ל", "יש", "אונאה", "לפרוטות", "הקדשות", "אמר", "קרא", "(ויקרא", "כה,", "כה)", "אחיו", "אחיו", "ולא", "הקדש"]

abbrev inScope (sacred small includeSmall : Bool) := !sacred && (!small || includeSmall)

theorem textualCase (s : Bool) :
    ((words.drop 2).take 6 = ["המוכר", "שטרותיו", "לבשם", "יש", "להם", "אונאה"] ∧
     (words.drop 13).take 7 = ["אין", "אונאה", "לפרוטות", "קמ\"ל", "יש", "אונאה", "לפרוטות"]) ∧
    (inScope false s true ≠ inScope false s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s i : Bool) :
    ((words.drop 26).take 4 = ["אחיו", "אחיו", "ולא", "הקדש"]) ∧
    (inScope true s i = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.PaperForThePerfumer
