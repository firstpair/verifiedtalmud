import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 51a:7–8. Rav Yosef’s allocation of two precedents to the two requests of Rav Nahman. -/
namespace Talmud.ColdAndCooked
open Catalog

inductive Request where | cold | water deriving DecidableEq
def precedent (reporter actor : Person) (r : Request) : Option Person :=
  if reporter = «rav-yosef-b-chiyya» ∧ actor = «rav-nachman-b-yaakov» then some (if r = .cold then «shmuel-(amora)» else «rav») else none
def attribution7 : List String := ["אמר", "ליה", "רב", "נחמן", "לדרו", "עבדיה", "אטמין", "לי", "צונן", "ואייתי", "לי", "מיא", "דאחים", "קפילא", "ארמאה", "שמע", "רבי", "אמי", "ואיקפד", "אמר", "רב", "יוסף", "מ\"ט", "איקפד", "כרבוותיה", "עביד", "חדא", "כרב", "וחדא", "כשמואל"]
def attribution8 : List String := ["כשמואל", "דאמר", "רב", "יהודה", "אמר", "שמואל", "מותר", "להטמין", "את", "הצונן", "כרב", "דאמר", "רב", "שמואל", "בר", "רב", "יצחק", "אמר", "רב", "כל", "שהוא", "נאכל", "כמות", "שהוא", "חי", "אין", "בו", "משום", "בשולי", "נכרים"]

def participant (p : Person) : Bool :=
  if p = «daru-of-rav-nahman» then decide ((attribution7.drop 4).take 2 = ["לדרו", "עבדיה"]) else
  if p = «rabbi-ammi» then decide ((attribution7.drop 16).take 2 = ["רבי", "אמי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution8.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((attribution8.drop 12).take 5 = ["רב", "שמואל", "בר", "רב", "יצחק"]) else
  false

theorem attribution : (participant «daru-of-rav-nahman» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true) ∧
    (precedent «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» .cold = some «shmuel-(amora)» ∧ precedent «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» .water = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide
theorem recover (a b : Request) : (participant «daru-of-rav-nahman» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true) ∧
    (precedent «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» a = precedent «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ColdAndCooked
