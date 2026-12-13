import VerifiedTalmud.Catalog
/-! 51a:7–8. Rav Yosef’s allocation of two precedents to the two requests of Rav Nahman. -/
namespace Talmud.ColdAndCooked
open Catalog

inductive Request where | cold | water deriving DecidableEq
def precedent (reporter actor : Person) (r : Request) : Option Person :=
  if reporter = «rav-yosef-b-chiyya» ∧ actor = «rav-nachman-b-yaakov» then some (if r = .cold then «shmuel-(amora)» else «rav») else none
theorem attribution : precedent «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» .cold = some «shmuel-(amora)» ∧ precedent «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» .water = some «rav» := by decide
theorem recover (a b : Request) : precedent «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» a = precedent «rav-yosef-b-chiyya» «rav-nachman-b-yaakov» b ↔ a = b := by
  cases a <;> cases b <;> decide

end Talmud.ColdAndCooked
