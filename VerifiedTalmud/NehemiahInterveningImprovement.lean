import VerifiedTalmud.Catalog
/-! 65b:10. Fix the original assessment and the later deterioration and death. Use the other branch only for the opening opinion. The model tests only this particular ground for exemption. Its absence does not settle a different case. -/
namespace Talmud.NehemiahInterveningImprovement
open Catalog

def words : List String := ["המכה", "את", "חבירו", "ואמדוהו", "למיתה", "והקל", "ממה", "שהיה", "לאחר", "מכאן", "הכביד", "ומת", "חייב", "ר'", "נחמיה", "אומר", "פטור", "שרגלים", "לדבר:"]

def exempt (p : Person) (improved : Bool) := p = «rabbi-nehemiyah» ∧ improved = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 14).take 1 = ["נחמיה"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 5).take 3 = ["והקל", "ממה", "שהיה"] ∧
     (words.drop 8).take 5 = ["לאחר", "מכאן", "הכביד", "ומת", "חייב"] ∧
     (words.drop 14).take 3 = ["נחמיה", "אומר", "פטור"]) ∧
    (exempt p true ↔ p = «rabbi-nehemiyah») := by
  refine ⟨by decide, ?_⟩
  simp [exempt]

theorem consequence (p : Person) (i : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 3).take 2 = ["ואמדוהו", "למיתה"] ∧
     (words.drop 5).take 3 = ["והקל", "ממה", "שהיה"] ∧
     (words.drop 16).take 3 = ["פטור", "שרגלים", "לדבר:"]) ∧
    (p ≠ «rabbi-nehemiyah» → ((exempt p i ↔ exempt «rabbi-nehemiyah» i) ↔ i = false)) := by
  refine ⟨by decide, ?_⟩
  intro h
  cases i <;> simp [exempt,h]

end Talmud.NehemiahInterveningImprovement
