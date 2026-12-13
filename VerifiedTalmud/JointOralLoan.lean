import VerifiedTalmud.Catalog
/-! 42a:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.JointOralLoan
open Catalog

def words : List String := ["וכי", "תימא", "רב", "תנא", "הוא", "ופליג", "והא", "רב", "ושמואל", "דאמרי", "תרוייהו", "מלוה", "על", "פה", "אינו", "גובה", "לא", "מן", "היורשים", "ולא", "מן", "הלקוחות"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav» then atWords ["רב"] else
  if p = «shmuel-(amora)» then atWords ["ושמואל"] else
  []

theorem consensus :
    witness «rav» = [2, 7] ∧
    witness «shmuel-(amora)» = [8] ∧
    atWords ["רב", "ושמואל", "דאמרי", "תרוייהו"] = [7] ∧
    atWords ["מלוה", "על", "פה"] = [11] := by decide

theorem parties :
    witness «rav» = [2, 7] ∧
    witness «shmuel-(amora)» = [8] ∧
    atWords ["אינו", "גובה"] = [14] ∧
    atWords ["לא", "מן", "היורשים"] = [16] ∧
    atWords ["ולא", "מן", "הלקוחות"] = [19] := by decide

end Talmud.JointOralLoan
