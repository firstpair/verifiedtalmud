import VerifiedTalmud.Catalog
/-! 60b:5. The two answers must be distributed one to each of the two participants. No attribution is assumed beyond the wording of this paragraph. -/
namespace Talmud.RemainderDebate
open Catalog

def words : List String := ["ואמרינן", "מאי", "בינייהו", "רבי", "יוחנן", "ור'", "יהושע", "בן", "לוי", "חד", "אמר", "משמעות", "דורשין", "איכא", "בינייהו", "וחד", "אמר", "שירים", "מעכבי", "איכא", "בינייהו"]

def named (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 6).take 3 = ["יהושע", "בן", "לוי"]) else
  false
def fits (a b : Bool) := a != b

theorem alternatives (a b : Bool) :
    named «rabbi-yochanan-b-napacha» = true ∧
    named «rabbi-yehoshua-b-levi» = true ∧
    (words.drop 11).take 4 = ["משמעות", "דורשין", "איכא", "בינייהו"] ∧
    (words.drop 17).take 4 = ["שירים", "מעכבי", "איכא", "בינייהו"] ∧
    (fits a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  cases a <;> cases b <;> decide

theorem symmetry (a b : Bool) :
    named «rabbi-yochanan-b-napacha» = true ∧
    named «rabbi-yehoshua-b-levi» = true ∧
    (words.drop 9).take 2 = ["חד", "אמר"] ∧
    (words.drop 15).take 2 = ["וחד", "אמר"] ∧
    (fits a b = true → fits b a = true ∧ a ≠ b) := by
  cases a <;> cases b <;> decide

end Talmud.RemainderDebate
