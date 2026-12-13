import VerifiedTalmud.Catalog
/-! 84a:6. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.OxAndKid
open Catalog

def words : List String := ["רבא", "אמר", "מה", "הן", "קתני", "והכי", "קתני", "כל", "הנאכל", "בשור", "הגדול", "בשלקא", "יאכל", "בגדי", "הרך", "בצלי", "ומה", "הן", "ראשי", "כנפים", "והסחוסי'"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  []

theorem transfer :
    witness «rava» = [0] ∧
    atWords ["בשור", "הגדול", "בשלקא"] = [9] ∧
    atWords ["בגדי", "הרך", "בצלי"] = [13] := by decide

theorem expansion :
    witness «rava» = [0] ∧
    atWords ["מה", "הן", "קתני"] = [2] ∧
    atWords ["ומה", "הן", "ראשי", "כנפים"] = [16] := by decide

end Talmud.OxAndKid
