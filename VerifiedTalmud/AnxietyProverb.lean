import VerifiedTalmud.Catalog
/-! 100b:6. The two answers must be distributed one to each of the two participants. No attribution is assumed beyond the wording of this paragraph. -/
namespace Talmud.AnxietyProverb
open Catalog

def words : List String := ["אלא", "משום", "דכתיב", "לא", "תעיל", "דויא", "בלבך", "דגברי", "גיברין", "קטל", "דויא", "הא", "שלמה", "אמרה", "(משלי", "יב,", "כה)", "דאגה", "בלב", "איש", "ישחנה", "ר'", "אמי", "ור'", "אסי", "חד", "אמר", "ישיחנה", "מדעתו", "וחד", "אמר", "ישיחנה", "לאחרים"]

def named (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 12).take 1 = ["שלמה"]) else
  if p = «rabbi-ammi» then decide ((words.drop 22).take 1 = ["אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 24).take 1 = ["אסי"]) else
  false
def fits (a b : Bool) := a != b

theorem alternatives (a b : Bool) :
    named «king-solomon» = true ∧
    named «rabbi-ammi» = true ∧
    named «rabbi-assi» = true ∧
    (words.drop 27).take 2 = ["ישיחנה", "מדעתו"] ∧
    (words.drop 31).take 2 = ["ישיחנה", "לאחרים"] ∧
    (fits a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  cases a <;> cases b <;> decide

theorem symmetry (a b : Bool) :
    named «king-solomon» = true ∧
    named «rabbi-ammi» = true ∧
    named «rabbi-assi» = true ∧
    (words.drop 25).take 2 = ["חד", "אמר"] ∧
    (words.drop 29).take 2 = ["וחד", "אמר"] ∧
    (fits a b = true → fits b a = true ∧ a ≠ b) := by
  cases a <;> cases b <;> decide

end Talmud.AnxietyProverb
