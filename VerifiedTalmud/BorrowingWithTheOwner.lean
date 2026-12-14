import VerifiedTalmud.Catalog
/-! 97a:6–8. The flag marks that the owner was already pouring water for him when the loan began. The clever lender reverses the order. Count the teacher of children, the planter, the butcher, the bloodletter and the town scribe as one each. -/
namespace Talmud.BorrowingWithTheOwner
open Catalog

def paragraph6 : List String := ["אמר", "רבא", "האי", "מאן", "דבעי", "למישאל", "מידי", "מחבריה", "וליפטר", "נימא", "ליה", "אשקיין", "מיא", "דהוי", "שאילה", "בבעלים"]
def paragraph7 : List String := ["ואי", "פקח", "הוא", "נימא", "ליה", "שאיל", "ברישא", "והדר", "אשקייך"]
def paragraph8 : List String := ["אמר", "רבא", "מקרי", "דרדקי", "שתלא", "טבחא", "ואומנא", "ספר", "מתא", "כולהון", "בעידן", "עבידתייהו", "כשאילה", "בבעלים", "דמו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev borrowerExempt (ownerServingAtLoan : Bool) := ownerServingAtLoan
abbrev serving (waterBeforeLoan : Bool) := waterBeforeLoan

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "האי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 5 = ["אשקיין", "מיא", "דהוי", "שאילה", "בבעלים"]) ∧
    (borrowerExempt (serving w) = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b c d e : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 27).take 7 = ["מקרי", "דרדקי", "שתלא", "טבחא", "ואומנא", "ספר", "מתא"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → a + b + c + d + e = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BorrowingWithTheOwner
