import VerifiedTalmud.Catalog
/-! 39a:20. The two answers must be distributed one to each of the two participants. No attribution is assumed beyond the wording of this paragraph. -/
namespace Talmud.PriorityUnnamed
open Catalog

def words : List String := ["גמ׳", "איתמר", "ביאת", "קטן", "וחליצת", "גדול", "פליגי", "בה", "ר'", "יוחנן", "ור'", "יהושע", "בן", "לוי", "חד", "אמר", "ביאת", "קטן", "עדיפא", "וחד", "אמר", "חליצת", "גדול", "עדיפא"]

def named (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 11).take 3 = ["יהושע", "בן", "לוי"]) else
  false
def fits (a b : Bool) := a != b

theorem alternatives (a b : Bool) :
    named «rabbi-yochanan-b-napacha» = true ∧
    named «rabbi-yehoshua-b-levi» = true ∧
    (words.drop 16).take 3 = ["ביאת", "קטן", "עדיפא"] ∧
    (words.drop 21).take 3 = ["חליצת", "גדול", "עדיפא"] ∧
    (fits a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  cases a <;> cases b <;> decide

theorem symmetry (a b : Bool) :
    named «rabbi-yochanan-b-napacha» = true ∧
    named «rabbi-yehoshua-b-levi» = true ∧
    (words.drop 14).take 2 = ["חד", "אמר"] ∧
    (words.drop 19).take 2 = ["וחד", "אמר"] ∧
    (fits a b = true → fits b a = true ∧ a ≠ b) := by
  cases a <;> cases b <;> decide

end Talmud.PriorityUnnamed
