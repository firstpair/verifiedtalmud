import VerifiedTalmud.Catalog
/-! 25a:18. The question looks for prohibition in the first case with permission in the corresponding comparison. The objection infers that the corresponding one-woman case is also prohibited from the rule even with two women. This rules out the sought distinction. -/
namespace Talmud.TheSingleManInTheSeclusionQuestion
open Catalog

def words : List String := ["לא", "תתייחד", "אשה", "עמהם:", "במאי", "עסקינן", "אילימא", "בחד", "דכוותה", "גבי", "ישראל", "מי", "שרי", "והתנן", "לא", "יתייחד", "איש", "אחד", "עם", "שתי", "נשים"]

abbrev contrast520 (firstAllowed secondAllowed : Bool) := !firstAllowed && secondAllowed

theorem textualCase  :
    ((words.drop 0).take 4 = ["לא", "תתייחד", "אשה", "עמהם:"] ∧
     (words.drop 6).take 7 = ["אילימא", "בחד", "דכוותה", "גבי", "ישראל", "מי", "שרי"]) ∧
    (contrast520 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 13).take 8 = ["והתנן", "לא", "יתייחד", "איש", "אחד", "עם", "שתי", "נשים"]) ∧
    (contrast520 a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheSingleManInTheSeclusionQuestion
