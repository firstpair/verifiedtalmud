import VerifiedTalmud.Catalog
/-! 65b:9. The school cites Sarah’s reference to her lord, identified as Abraham in the aligned explanation. The second report shifts the reference to the first person. The school connects this change with peace. -/
namespace Talmud.YishmaelsSchoolOnReportingForPeace
open Catalog

def words : List String := ["דבי", "רבי", "ישמעאל", "תנא", "גדול", "השלום", "שאף", "הקדוש", "ברוך", "הוא", "שינה", "בו", "דמעיקרא", "כתיב", "(בראשית", "יח,", "יב)", "ואדוני", "זקן", "ולבסוף", "כתיב", "ואני", "זקנתי:"]

abbrev school := «rabbi-yishmael-b-elisha»
abbrev firstReport := (words.drop 17).take 2
abbrev secondReport := words.drop 21

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 6 = ["דבי", "רבי", "ישמעאל", "תנא", "גדול", "השלום"] ∧
     (words.drop 17).take 2 = ["ואדוני", "זקן"]) ∧
    (school = «rabbi-yishmael-b-elisha» ∧ firstReport = ["ואדוני","זקן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 19).take 4 = ["ולבסוף", "כתיב", "ואני", "זקנתי:"]) ∧
    (secondReport = ["ואני","זקנתי:"] ∧ firstReport ≠ secondReport) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YishmaelsSchoolOnReportingForPeace
