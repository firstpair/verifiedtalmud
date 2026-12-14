import VerifiedTalmud.Catalog
/-! 62b:22. The two answers must be distributed one to each of the two participants. No attribution is assumed beyond the wording of this paragraph. -/
namespace Talmud.OpeningsLaidBare
open Catalog

def words : List String := ["וה'", "פתהן", "יערה", "רב", "ושמואל", "חד", "אמר", "שנשפכו", "כקיתון", "וחד", "אמר", "שנעשו", "פתחיהן", "כיער"]

def named (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["ושמואל"]) else
  false
def fits (a b : Bool) := a != b

theorem alternatives (a b : Bool) :
    named «rav» = true ∧
    named «shmuel-(amora)» = true ∧
    (words.drop 7).take 2 = ["שנשפכו", "כקיתון"] ∧
    (words.drop 11).take 3 = ["שנעשו", "פתחיהן", "כיער"] ∧
    (fits a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  cases a <;> cases b <;> decide

theorem symmetry (a b : Bool) :
    named «rav» = true ∧
    named «shmuel-(amora)» = true ∧
    (words.drop 5).take 2 = ["חד", "אמר"] ∧
    (words.drop 9).take 2 = ["וחד", "אמר"] ∧
    (fits a b = true → fits b a = true ∧ a ≠ b) := by
  cases a <;> cases b <;> decide

end Talmud.OpeningsLaidBare
