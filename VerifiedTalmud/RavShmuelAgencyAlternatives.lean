import VerifiedTalmud.Catalog
/-! 45b:1. Check that the proposed appointment of an agent precedes the alternative suggestion of prior discussion. The paired attribution follows both questions and lies within the response introduced by the explicit-report formula. -/
namespace Talmud.RavShmuelAgencyAlternatives
open Catalog

def words : List String := ["שמא", "נתרצה", "הבן", "לא", "אמרינן", "אמרי", "ליה", "רבנן", "לרבינא", "ודילמא", "שליח", "שויה", "לא", "חציף", "איניש", "לשויי", "לאבוה", "שליח", "ודילמא", "ארצויי", "ארצייה", "קמיה", "אמר", "ליה", "רבה", "בר", "שימי", "בפירוש", "אמר", "מר", "דלא", "סבר", "להא", "דרב", "ושמואל"]

def agency : Nat := 9
def priorTalk : Nat := 18
def response : Nat := 27

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 33).take 1 = ["דרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 34).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 3 = ["ודילמא", "שליח", "שויה"] ∧
     (words.drop 18).take 4 = ["ודילמא", "ארצויי", "ארצייה", "קמיה"]) ∧
    (agency < priorTalk ∧ priorTalk < response) := by
  refine ⟨by decide, ?_⟩
  unfold agency priorTalk response
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 8 = ["בפירוש", "אמר", "מר", "דלא", "סבר", "להא", "דרב", "ושמואל"]) ∧
    (priorTalk < response ∧ response + 6 = 33) := by
  refine ⟨by decide, ?_⟩
  unfold priorTalk response
  decide

end Talmud.RavShmuelAgencyAlternatives
