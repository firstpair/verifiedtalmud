import VerifiedTalmud.Catalog
/-! 67a:7. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TripleDeviation
open Catalog

def words : List String := ["אמר", "רבא", "ונימא", "ליה", "אשם", "ששחטו", "בדרום", "לשם", "שלמים", "בשינוי", "בעלים", "ששינה", "את", "שמו", "ושינה", "את", "מקומו", "ושינה", "את", "מעשיו"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  []

theorem proposal :
    witness «rava» = [1] ∧
    atWords ["אשם", "ששחטו", "בדרום"] = [4] ∧
    atWords ["לשם", "שלמים"] = [7] ∧
    atWords ["בשינוי", "בעלים"] = [9] := by decide

theorem terms :
    witness «rava» = [1] ∧
    atWords ["את", "שמו"] = [12] ∧
    atWords ["את", "מקומו"] = [15] ∧
    atWords ["את", "מעשיו"] = [18] := by decide

end Talmud.TripleDeviation
