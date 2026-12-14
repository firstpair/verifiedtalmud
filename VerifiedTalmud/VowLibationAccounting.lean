import VerifiedTalmud.Catalog
/-! 107b:3–4. Use nonnegative values in one unit and model each stated valuation as a minimum. Wine stands for all accompanying libations. If the libations fit within the quoted sum, the least animal valuation under the inclusive reading is lower by exactly their cost. -/
namespace Talmud.VowLibationAccounting
open Catalog

def paragraph3 : List String := ["הרי", "עלי", "שור", "יביא", "הוא", "ונסכיו", "במנה", "עגל", "יביא", "הוא", "ונסכיו", "בחמש", "איל", "יביא", "הוא", "ונסכיו", "בשתים", "כבש", "יביא", "הוא", "ונסכיו", "בסלע"]
def paragraph4 : List String := ["שור", "במנה", "יביא", "במנה", "חוץ", "מנסכיו", "עגל", "בחמש", "יביא", "בחמש", "חוץ", "מנסכיו", "איל", "בשתים", "יביא", "בשתים", "חוץ", "מנסכיו", "כבש", "בסלע", "יביא", "בסלע", "חוץ", "מנסכיו"]

def words : List String := paragraph3 ++ paragraph4
def inclusive (price wine budget : Nat) := budget ≤ price + wine
def exclusive (price budget : Nat) := budget ≤ price

theorem textualCase (p w b : Nat) :
    ((words.drop 2).take 5 = ["שור", "יביא", "הוא", "ונסכיו", "במנה"] ∧
     (words.drop 22).take 6 = ["שור", "במנה", "יביא", "במנה", "חוץ", "מנסכיו"]) ∧
    ((inclusive p w b ∧ ¬ exclusive p b) ↔ p < b ∧ b - p ≤ w) := by
  refine ⟨by decide, ?_⟩
  unfold inclusive exclusive
  omega

theorem consequence (w b : Nat) :
    ((words.drop 17).take 5 = ["כבש", "יביא", "הוא", "ונסכיו", "בסלע"] ∧
     (words.drop 40).take 6 = ["כבש", "בסלע", "יביא", "בסלע", "חוץ", "מנסכיו"]) ∧
    (w ≤ b → (inclusive (b-w) w b ∧ exclusive b b ∧ b - (b-w) = w)) := by
  refine ⟨by decide, ?_⟩
  unfold inclusive exclusive
  omega

end Talmud.VowLibationAccounting
