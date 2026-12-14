import VerifiedTalmud.Catalog
/-! 29b:19. He married at sixteen and attributes his superiority over his colleagues to that. The model checks the age against an earlier marriage: a man who marries at n ≤ 14 marries at least two years earlier than he did. He imagines marrying at fourteen, two years before his actual marriage. -/
namespace Talmud.RavHisdaMarriedAtSixteen
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "האי", "דעדיפנא", "מחבראי", "דנסיבנא", "בשיתסר", "ואי", "הוה", "נסיבנא", "בארביסר"]

abbrev marriedAt : Nat := 16
abbrev couldHaveMarriedAt : Nat := 14

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 5 = ["אמר", "רב", "חסדא", "האי", "דעדיפנא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 6).take 2 = ["דנסיבנא", "בשיתסר"]) ∧
    (n ≤ couldHaveMarriedAt → marriedAt - n ≥ 2) := by
  refine ⟨by decide, ?_⟩
  unfold couldHaveMarriedAt marriedAt
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 8).take 4 = ["ואי", "הוה", "נסיבנא", "בארביסר"]) ∧
    (marriedAt = couldHaveMarriedAt + 2 ∧ (n ≥ marriedAt → n > couldHaveMarriedAt)) := by
  refine ⟨by decide, ?_⟩
  unfold marriedAt couldHaveMarriedAt
  omega

end Talmud.RavHisdaMarriedAtSixteen
