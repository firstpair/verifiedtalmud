import VerifiedTalmud.Catalog
/-! 13a:6. Under Nahman bar Yitzhak’s proposed reading, the disciple’s statement can appear reasonable independently of who uttered the assessment. Compare a stricter attribution requirement with the reported wording. Treat plausibility and personal attribution as distinct premises. -/
namespace Talmud.AJudgmentOfPlausibilityInEruvin
open Catalog

def words : List String := ["ור\"נ", "בר", "יצחק", "אמר", "נראין", "איתמר"]

abbrev resolver := «rav-nahman-b-yitzhak»
abbrev compatible (directRequired personallySaid reasonable : Bool) := reasonable && (!directRequired || personallySaid)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 3 = ["ור\"נ", "בר", "יצחק"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 6 = ["ור\"נ", "בר", "יצחק", "אמר", "נראין", "איתמר"]) ∧
    (resolver = «rav-nahman-b-yitzhak» ∧ compatible false p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p r : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 4).take 2 = ["נראין", "איתמר"]) ∧
    (compatible true p r ≠ compatible false p r ↔ p = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

end Talmud.AJudgmentOfPlausibilityInEruvin
