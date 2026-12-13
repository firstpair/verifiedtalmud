import VerifiedTalmud.Catalog
/-! 52a:6. Rav Ḥiyya bar Ashi and Rav Ḥiyya bar Avin identify the teachers. Rav and Shmuel diverge only when the strap serves to restrain the animal. A ruling against adornment is common to both. Permission for restraint uniquely identifies Shmuel among the two accounts. -/
namespace Talmud.AdornmentOrRestraint
open Catalog

def words : List String := ["ומאי", "חזית", "דמסמית", "הא", "מקמי", "הא", "סמי", "הא", "מקמי", "הא", "(דאשכחן", "שמואל", "הוא", "דאמר", "לנוי", "אסור", "לשמר", "מותר", "דאתמר)", "רב", "חייא", "בר", "אשי", "אמר", "רב", "בין", "לנוי", "בין", "לשמר", "אסור", "ורב", "חייא", "בר", "אבין", "אמר", "שמואל", "לנוי", "אסור", "לשמר", "מותר"]

def allows (teacher : Person) (guard : Bool) := decide (teacher = «shmuel-(amora)») && guard

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 19).take 4 = ["רב", "חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((words.drop 24).take 2 = ["רב", "בין"]) else
  if p = «rav-hiyya-b-avin» then decide ((words.drop 30).take 4 = ["ורב", "חייא", "בר", "אבין"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 35).take 2 = ["שמואל", "לנוי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 7 = ["אמר", "רב", "בין", "לנוי", "בין", "לשמר", "אסור"] ∧
     (words.drop 34).take 6 = ["אמר", "שמואל", "לנוי", "אסור", "לשמר", "מותר"]) ∧
    (allows «rav» g ≠ allows «shmuel-(amora)» g ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (p : Person) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 8 = ["(דאשכחן", "שמואל", "הוא", "דאמר", "לנוי", "אסור", "לשמר", "מותר"]) ∧
    ((p = «rav» ∨ p = «shmuel-(amora)») → (allows p false = false ∧ (allows p true = true ↔ p = «shmuel-(amora)»))) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl|rfl) <;> decide

end Talmud.AdornmentOrRestraint
