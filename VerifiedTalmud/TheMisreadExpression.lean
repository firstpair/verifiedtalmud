import VerifiedTalmud.Catalog
/-! 117a:25. Compare Rabbi Yohanan’s first interpretation with the students’ account of a habitual expression. Assume these explanations exhaust the model. The Babylonian is identified in the aligned text as Rav Kahana. No numbered identity is selected. -/
namespace Talmud.TheMisreadExpression
open Catalog

def words : List String := ["חזא", "דפרטיה", "שפוותיה", "סבר", "אחוך", "קמחייך", "ביה", "חלש", "דעתיה", "ונח", "נפשיה", "למחר", "אמר", "להו", "רבי", "יוחנן", "לרבנן", "חזיתו", "לבבלאה", "היכי", "עביד", "אמרו", "ליה", "דרכיה", "הכי", "על", "לגבי", "מערתא", "חזא", "דהוה"]

abbrev appearance (habit mockery : Bool) := habit || mockery

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 7 = ["חזא", "דפרטיה", "שפוותיה", "סבר", "אחוך", "קמחייך", "ביה"]) ∧
    ((∀ m : Bool, appearance h m = true → m = true) ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 8 = ["חזיתו", "לבבלאה", "היכי", "עביד", "אמרו", "ליה", "דרכיה", "הכי"]) ∧
    (appearance true false = appearance false true ∧ appearance true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheMisreadExpression
