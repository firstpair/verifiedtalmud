import VerifiedTalmud.Catalog
/-! 124b:22. For an already broken jar cover the teaching cited in support of Shmuel treats it and its existing pieces alike. Discarding the cover reverses the result for either. Moving an available fragment and breaking off a new one give different answers exactly when the item has not been discarded. Intended reuse as a lid or support does not authorize the new break. -/
namespace Talmud.ShmuelAndTheBrokenJarCover
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "מגופת", "חבית", "שנכתתה", "מותר", "לטלטל", "בשבת", "תניא", "נמי", "הכי", "מגופה", "שנכתתה", "היא", "ושבריה", "מותר", "לטלטלה", "בשבת", "ולא", "יספות", "ממנה", "שבר", "לכסות", "בה", "את", "הכלי", "ולסמוך", "בה", "כרעי", "המטה", "ואם", "זרקה", "באשפה", "אסור"]

def supported (discarded newBreak : Bool) := !discarded && !newBreak

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 5 = ["היא", "ושבריה", "מותר", "לטלטלה", "בשבת"] ∧
     (words.drop 33).take 4 = ["ואם", "זרקה", "באשפה", "אסור"]) ∧
    (supported d false = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 21).take 12 = ["ולא", "יספות", "ממנה", "שבר", "לכסות", "בה", "את", "הכלי", "ולסמוך", "בה", "כרעי", "המטה"]) ∧
    (supported d false ≠ supported d true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ShmuelAndTheBrokenJarCover
