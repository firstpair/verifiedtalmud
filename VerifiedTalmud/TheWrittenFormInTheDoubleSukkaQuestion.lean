import VerifiedTalmud.Catalog
/-! 9b:9. Check the actual form printed in the objection. The plural reading motivates the proposed pair of shelters. Verify the textual contrast used by Rav Nahman bar Yitzhak. Treat the inference to a single shelter as his reading. -/
namespace Talmud.TheWrittenFormInTheDoubleSukkaQuestion
open Catalog

def words : List String := ["אדרבה", "בסוכות", "תרתי", "משמע", "אמר", "רב", "נחמן", "בר", "יצחק", "בסכת", "כתיב"]

abbrev pluralForm := words[1]!
abbrev writtenForm := words[9]!

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 5).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 4 = ["אדרבה", "בסוכות", "תרתי", "משמע"]) ∧
    (pluralForm.toList.count 'ו' = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 4).take 7 = ["אמר", "רב", "נחמן", "בר", "יצחק", "בסכת", "כתיב"]) ∧
    (pluralForm.toList.filter (fun c => c != 'ו') = writtenForm.toList ∧ writtenForm.toList.count 'ו' = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheWrittenFormInTheDoubleSukkaQuestion
