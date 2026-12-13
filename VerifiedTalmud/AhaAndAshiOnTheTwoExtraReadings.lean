import VerifiedTalmud.Catalog
/-! 6b:6–7. Encode the repeated noun and the particle as separate grounds for the two positions. If the products analogy works for either side, divergence requires its absence and exactly one other ground. The comparison offered in the question adds a ground to both positions where neither had one precisely when both particular derivations are absent. This does not assume the analogy was accepted. -/
namespace Talmud.AhaAndAshiOnTheTwoExtraReadings
open Catalog

def paragraph6 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "אלא", "מעתה", "טעמא", "דרבנן", "מגמל", "גמל", "ור'", "שמעון", "מאת", "הגמל", "הא", "לאו", "הכי", "הוה", "אמינא", "חלב", "דבהמה", "טמאה", "שרי"]
def paragraph7 : List String := ["מאי", "שנא", "מהא", "דתניא", "הטמאים", "לאסור", "צירן", "ורוטבן", "וקיפה", "שלהן"]

def words : List String := paragraph6 ++ paragraph7
def available (repetition particle products : Bool) := (repetition || products, particle || products)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 2).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 6).take 2 = ["לרב", "אשי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 1 = ["שמעון"]) else
  false

theorem textualCase (r p a : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 4 = ["טעמא", "דרבנן", "מגמל", "גמל"] ∧
     (words.drop 15).take 3 = ["שמעון", "מאת", "הגמל"] ∧
     (words.drop 29).take 3 = ["מהא", "דתניא", "הטמאים"]) ∧
    ((available r p a).1 ≠ (available r p a).2 ↔ a = false ∧ r ≠ p) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> cases a <;> decide

theorem consequence (r p : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 3 = ["הא", "לאו", "הכי"] ∧
     (words.drop 32).take 5 = ["לאסור", "צירן", "ורוטבן", "וקיפה", "שלהן"]) ∧
    ((available r p false).1 ≠ (available r p true).1 ∧ (available r p false).2 ≠ (available r p true).2 ↔ r = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

end Talmud.AhaAndAshiOnTheTwoExtraReadings
