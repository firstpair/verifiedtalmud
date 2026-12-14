import VerifiedTalmud.Catalog
/-! 5b:4–7. The first flag says the oath matches what the court will award, the second that it keeps his original claim to the whole garment. The court will not award him the whole, so an oath to that effect is not administered. Swearing that half is his would undermine his claim to the whole; Rav Huna’s wording says: all of it is mine, and according to your ruling I swear that I own no less than half. It both matches the award and keeps his claim. -/
namespace Talmud.RavHunaHalfOathFormula
open Catalog

def paragraph4 : List String := ["זה", "ישבע", "שאין", "לו", "בה", "פחות", "מחציה", "[וכו']:", "על", "דאית", "ליה", "משתבע", "או", "על", "דלית", "ליה", "משתבע", "אמר", "רב", "הונא", "דאמר", "שבועה", "שיש", "לי", "בה", "ואין", "לי", "בה", "פחות", "מחציה"]
def paragraph5 : List String := ["ונימא", "שבועה", "שכולה", "שלי", "ומי", "יהבינן", "ליה", "כולה"]
def paragraph6 : List String := ["ונימא", "שבועה", "שחציה", "שלי", "מרע", "ליה", "לדיבוריה"]
def paragraph7 : List String := ["השתא", "נמי", "מרע", "ליה", "לדיבוריה", "דאמר", "כולה", "שלי", "ולדבריכם", "שבועה", "שיש", "לי", "בה", "ואין", "לי", "בה", "פחות", "מחציה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev fittingOath (matchesAward keepsClaim : Bool) : Bool := matchesAward && keepsClaim

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 17).take 4 = ["אמר", "רב", "הונא", "דאמר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 30).take 8 = ["ונימא", "שבועה", "שכולה", "שלי", "ומי", "יהבינן", "ליה", "כולה"]) ∧
    (fittingOath false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 53).take 10 = ["ולדבריכם", "שבועה", "שיש", "לי", "בה", "ואין", "לי", "בה", "פחות", "מחציה"]) ∧
    (fittingOath true true = true ∧ fittingOath m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RavHunaHalfOathFormula
