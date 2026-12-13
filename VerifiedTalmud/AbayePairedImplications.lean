import VerifiedTalmud.Catalog
/-! 59b:4. The first implication in Abaye’s objection and its contrapositive. These are premises under discussion in a particular case. -/
namespace Talmud.AbayePairedImplications
open Catalog

def words : List String := ["אמר", "ליה", "אביי", "ממה", "נפשך", "אי", "בעולה", "הויא", "זונה", "נמי", "הויא", "ואי", "זונה", "לא", "הויא", "בעולה", "נמי", "לא", "הויא", "וכי", "תימא", "מידי", "דהויא", "אמוכת", "עץ", "שלא", "כדרכה", "אם", "כן", "אין", "לך", "אשה", "שכשרה", "לכהונה", "שלא", "נעשית", "מוכת", "עץ", "על", "ידי", "צרור"]

def named (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "ליה", "אביי"]) else
  false
def implication (a b : Bool) := !a || b

theorem contra (a b : Bool) :
    named «abaye» = true ∧
    (words.drop 5).take 6 = ["אי", "בעולה", "הויא", "זונה", "נמי", "הויא"] ∧
    (words.drop 11).take 8 = ["ואי", "זונה", "לא", "הויא", "בעולה", "נמי", "לא", "הויא"] ∧
    (implication a b = implication (!b) (!a)) := by
  cases a <;> cases b <;> decide

theorem missing (a b : Bool) :
    named «abaye» = true ∧
    (words.drop 3).take 2 = ["ממה", "נפשך"] ∧
    (words.drop 11).take 4 = ["ואי", "זונה", "לא", "הויא"] ∧
    (implication a b = false ↔ a = true ∧ b = false) := by
  cases a <;> cases b <;> decide

end Talmud.AbayePairedImplications
