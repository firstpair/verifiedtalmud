import VerifiedTalmud.Catalog
/-! 95a:18. The two answers must be distributed one to each of the two participants. No attribution is assumed beyond the wording of this paragraph. -/
namespace Talmud.NegligenceWithOwner
open Catalog

def words : List String := ["איתמר", "פשיעה", "בבעלים", "פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "חייב", "וחד", "אמר", "פטור"]

def named (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 5).take 2 = ["רב", "אחא"]) else
  if p = «ravina-(i)» then decide ((words.drop 7).take 1 = ["ורבינא"]) else
  false
def fits (a b : Bool) := a != b

theorem alternatives (a b : Bool) :
    named «rav-aha» = true ∧
    named «ravina-(i)» = true ∧
    (words.drop 8).take 3 = ["חד", "אמר", "חייב"] ∧
    (words.drop 11).take 3 = ["וחד", "אמר", "פטור"] ∧
    (fits a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  cases a <;> cases b <;> decide

theorem symmetry (a b : Bool) :
    named «rav-aha» = true ∧
    named «ravina-(i)» = true ∧
    (words.drop 8).take 2 = ["חד", "אמר"] ∧
    (words.drop 11).take 2 = ["וחד", "אמר"] ∧
    (fits a b = true → fits b a = true ∧ a ≠ b) := by
  cases a <;> cases b <;> decide

end Talmud.NegligenceWithOwner
