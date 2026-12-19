import VerifiedTalmud.Catalog
/-! 32b:23. Cutting a shofar is excluded under both the rabbinic and the Torah prohibitions in this Mishnah. Among the listed actions only applying water or wine is allowed. The list includes the five ways of reaching the horn. -/
namespace Talmud.ShofarFestivalPreparation
open Catalog

def words : List String := ["מתני׳", "שופר", "של", "ר\"ה", "אין", "מעבירין", "עליו", "את", "התחום", "ואין", "מפקחין", "עליו", "את", "הגל", "לא", "עולין", "באילן", "ולא", "רוכבין", "ע\"ג", "בהמה", "ולא", "שטין", "על", "פני", "המים", "ואין", "חותכין", "אותו", "בין", "בדבר", "שהוא", "משום", "שבות", "ובין", "בדבר", "שהוא", "משום", "לא", "תעשה", "אבל", "אם", "רצה", "ליתן", "לתוכו", "מים", "או", "יין", "יתן"]

inductive Action where
  | crossLimit | clearRubble | climb | ride | swim
  | cut (byTorahProhibition : Bool)
  | addWater | addWine
def allowed : Action → Bool
  | .addWater | .addWine => true
  | _ => false

theorem textualCase (biblical : Bool) :
    ((words.drop 26).take 14 = ["ואין", "חותכין", "אותו", "בין", "בדבר", "שהוא", "משום", "שבות", "ובין", "בדבר", "שהוא", "משום", "לא", "תעשה"]) ∧
    (allowed (.cut biblical) = false) := by
  refine ⟨by decide, ?_⟩
  cases biblical <;> decide

theorem consequence (a : Action) :
    ((words.drop 40).take 9 = ["אבל", "אם", "רצה", "ליתן", "לתוכו", "מים", "או", "יין", "יתן"]) ∧
    (allowed a = true ↔ a = .addWater ∨ a = .addWine) := by
  refine ⟨by decide, ?_⟩
  cases a <;> simp [allowed]

end Talmud.ShofarFestivalPreparation
