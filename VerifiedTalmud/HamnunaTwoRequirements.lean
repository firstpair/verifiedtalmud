import VerifiedTalmud.Catalog
/-! 55b:3. Two proposed requirements in Rav Hamnuna’s question. No choice between namesakes or between proposed answers is made. -/
namespace Talmud.HamnunaTwoRequirements
open Catalog

def words : List String := ["דבעי", "רב", "המנונא", "ישראל", "הבא", "על", "הבהמה", "בשוגג", "מהו", "תקלה", "וקלון", "בעינן", "והכא", "קלון", "איכא", "תקלה", "ליכא", "או", "דילמא", "קלון", "אע\"פ", "שאין", "תקלה"]

def meets (both disgrace consequence : Bool) := disgrace && (!both || consequence)

theorem test (d c : Bool) :
    ((words.drop 9).take 3 = ["תקלה", "וקלון", "בעינן"] ∧
     (words.drop 17).take 6 = ["או", "דילמא", "קלון", "אע\"פ", "שאין", "תקלה"]) ∧
    (meets true d c ≠ meets false d c ↔ d = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

theorem caseGiven  :
    ((words.drop 12).take 5 = ["והכא", "קלון", "איכא", "תקלה", "ליכא"]) ∧
    (meets true true false = false ∧ meets false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HamnunaTwoRequirements
