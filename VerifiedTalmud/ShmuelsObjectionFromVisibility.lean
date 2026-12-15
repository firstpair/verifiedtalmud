import VerifiedTalmud.Catalog
/-! 21b:2. Model only whether lack of awareness can be invoked in this comparison. Treat the pit as potentially unnoticed. Shmuel treats seeing the produce as defeating the same plea. This does not decide liability from other grounds. -/
namespace Talmud.ShmuelsObjectionFromVisibility
open Catalog

def words : List String := ["ושמואל", "אמר", "בעלמא", "בור", "ברשותו", "חייב", "דבשלמא", "בור", "איכא", "למימר", "לאו", "אדעתיה", "אלא", "פירות", "מי", "איכא", "למימר", "לאו", "אדעתיה", "הא", "חזי", "להו"]

abbrev inattentivePlea (visible : Bool) := !visible

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 5 = ["בור", "איכא", "למימר", "לאו", "אדעתיה"]) ∧
    (inattentivePlea false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 10 = ["אלא", "פירות", "מי", "איכא", "למימר", "לאו", "אדעתיה", "הא", "חזי", "להו"]) ∧
    (inattentivePlea v = false ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ShmuelsObjectionFromVisibility
