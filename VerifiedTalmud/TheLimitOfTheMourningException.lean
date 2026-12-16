import VerifiedTalmud.Catalog
/-! 46a:20. Model the obstacle raised by a majority against a single lenient authority. The mourning exception removes this obstacle. In ordinary rabbinic matters one cannot automatically extend the one-against-one case to one against many. This explains the value of an explicit ruling. -/
namespace Talmud.TheLimitOfTheMourningException
open Catalog

def words : List String := ["באבילות", "הוא", "דאקילו", "בה", "רבנן", "אבל", "בעלמא", "אפילו", "בדרבנן", "שני", "בין", "יחיד", "במקום", "יחיד", "בין", "יחיד", "במקום", "רבים"]

abbrev needsDistinction588 (mourning several : Bool) := !mourning && several

theorem textualCase (s : Bool) :
    ((words.drop 0).take 5 = ["באבילות", "הוא", "דאקילו", "בה", "רבנן"]) ∧
    (needsDistinction588 true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    ((words.drop 5).take 13 = ["אבל", "בעלמא", "אפילו", "בדרבנן", "שני", "בין", "יחיד", "במקום", "יחיד", "בין", "יחיד", "במקום", "רבים"]) ∧
    (needsDistinction588 m true ≠ needsDistinction588 m false ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheLimitOfTheMourningException
