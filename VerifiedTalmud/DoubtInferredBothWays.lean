import VerifiedTalmud.Catalog
/-! 29a:8–9. Only certainly impure meat is barred there, so the doubtful is eaten. The second clause allows only the certainly pure. Rav resolves this by the difference between one who can and cannot be asked. -/
namespace Talmud.DoubtInferredBothWays
open Catalog

def paragraph8 : List String := ["אמר", "רב", "גידל", "אמר", "רב", "דבר", "שיש", "בו", "דעת", "לישאל", "ואין", "בו", "דעת", "לישאל", "מהאי", "קרא", "נפקא", "(ויקרא", "ז,", "יט)", "והבשר", "אשר", "יגע", "בכל", "טמא", "לא", "יאכל", "ודאי", "טמא", "הוא", "דלא", "יאכל", "הא", "ספק", "טמא", "וספק", "טהור", "יאכל"]
def paragraph9 : List String := ["אימא", "סיפא", "(ויקרא", "ז,", "יט)", "והבשר", "כל", "טהור", "יאכל", "בשר", "ודאי", "טהור", "הוא", "דיאכל", "בשר", "הא", "ספק", "טמא", "וספק", "טהור", "לא", "יאכל"]

def words : List String := paragraph8 ++ paragraph9
abbrev doubtEaten (inferFromFirstClause : Bool) := inferFromFirstClause

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "גידל"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "דבר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 32).take 6 = ["הא", "ספק", "טמא", "וספק", "טהור", "יאכל"]) ∧
    (doubtEaten true = c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 53).take 7 = ["הא", "ספק", "טמא", "וספק", "טהור", "לא", "יאכל"]) ∧
    (a = true → b = false → doubtEaten a ≠ doubtEaten b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DoubtInferredBothWays
