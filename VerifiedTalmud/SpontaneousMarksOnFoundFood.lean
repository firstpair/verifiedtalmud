import VerifiedTalmud.Catalog
/-! 23a:9. Follow Rabba’s proposed reconstruction and assume no other identifying evidence. Assume an ordinary deliberate durable mark suffices. Vary vulnerability and whether the mark can arise by itself. -/
namespace Talmud.SpontaneousMarksOnFoundFood
open Catalog

def words : List String := ["ורבה", "אמר", "לך", "דכ\"ע", "סימן", "העשוי", "לידרס", "לא", "הוי", "סימן", "ואין", "מעבירין", "על", "האוכלין", "והכא", "בסימן", "הבא", "מאיליו", "קמיפלגי", "ת\"ק", "סבר", "לא", "הוי", "סימן", "ור\"י", "סבר", "הוי", "סימן"]

abbrev identifies (yehuda vulnerable spontaneous : Bool) := !vulnerable && (!spontaneous || yehuda)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 1 = ["ורבה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 1 = ["ור\"י"]) else
  false

theorem textualCase (y s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 10 = ["ורבה", "אמר", "לך", "דכ\"ע", "סימן", "העשוי", "לידרס", "לא", "הוי", "סימן"]) ∧
    (identifies y true s = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases s <;> decide

theorem consequence (v s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 14 = ["והכא", "בסימן", "הבא", "מאיליו", "קמיפלגי", "ת\"ק", "סבר", "לא", "הוי", "סימן", "ור\"י", "סבר", "הוי", "סימן"]) ∧
    (identifies true v s ≠ identifies false v s ↔ v = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases s <;> decide

end Talmud.SpontaneousMarksOnFoundFood
