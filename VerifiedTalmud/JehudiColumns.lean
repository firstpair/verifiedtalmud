import VerifiedTalmud.Catalog
/-! 26a:15. Taking the two counts in the question about Jehudi’s reading as alternatives gives exactly the integers from three through four. Neither of the proposed counts can be their sum. This bounds the literal reading before the exposition that follows. -/
namespace Talmud.JehudiColumns
open Catalog

def words : List String := ["ספר", "תורה", "שנשרף", "מנלן", "דכתיב", "(ירמיהו", "לו,", "כג)", "ויהי", "כקרא", "יהודי", "שלש", "דלתות", "וארבעה", "ויקרעה", "בתער", "הסופר", "והשלך", "אל", "האש", "אשר", "אל", "האח", "וגו'", "מאי", "שלש", "דלתות", "וארבעה"]

def reading (n : Nat) := n = 3 ∨ n = 4

def inPassage (p : Person) : Bool :=
  if p = «q18191849» then decide ((words.drop 10).take 1 = ["יהודי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «q18191849» = true ∧
     (words.drop 8).take 6 = ["ויהי", "כקרא", "יהודי", "שלש", "דלתות", "וארבעה"]) ∧
    (reading n ↔ 3 ≤ n ∧ n ≤ 4) := by
  refine ⟨by decide, ?_⟩
  unfold reading
  omega

theorem consequence (n : Nat) :
    (inPassage «q18191849» = true ∧
     (words.drop 24).take 4 = ["מאי", "שלש", "דלתות", "וארבעה"]) ∧
    (reading n → n < 3 + 4) := by
  refine ⟨by decide, ?_⟩
  unfold reading
  omega

end Talmud.JehudiColumns
