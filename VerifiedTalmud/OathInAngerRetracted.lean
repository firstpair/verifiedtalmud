import VerifiedTalmud.Catalog
/-! 110b:3. The first flag marks the covenant they made at Sinai, the second a binding oath that they will not enter. The speaker is written ר"א, so no person is linked. It was sworn in anger, and God retracts it, so it does not bind. -/
namespace Talmud.OathInAngerRetracted
open Catalog

def words : List String := ["ר\"א", "אומר", "(הן", "באין)", "לעולם", "הבא", "שנאמר", "(תהלים", "נ,", "ה)", "אספו", "לי", "חסידי", "כורתי", "בריתי", "עלי", "זבח", "אלא", "מה", "אני", "מקיים", "אשר", "נשבעתי", "באפי", "באפי", "נשבעתי", "וחוזרני", "בי"]

abbrev bindingOath (inAnger retracted : Bool) : Bool := !(inAnger && retracted)
abbrev hasShare (madeCovenant oathBinding : Bool) : Bool := madeCovenant && !oathBinding

theorem textualCase (o : Bool) :
    ((words.drop 10).take 7 = ["אספו", "לי", "חסידי", "כורתי", "בריתי", "עלי", "זבח"]) ∧
    (hasShare true false = true ∧ hasShare false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (r : Bool) :
    ((words.drop 24).take 4 = ["באפי", "נשבעתי", "וחוזרני", "בי"]) ∧
    (bindingOath true r = !r ∧ hasShare true (bindingOath true true) = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.OathInAngerRetracted
