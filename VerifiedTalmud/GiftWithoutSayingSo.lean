import VerifiedTalmud.Catalog
/-! 46b:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.GiftWithoutSayingSo
open Catalog

def words : List String := ["ושמואל", "סבר", "מעות", "מתנה", "אדם", "יודע", "שאין", "קידושין", "תופסין", "באחותו", "וגמר", "ונתן", "לשום", "מתנה", "ונימא", "לה", "לשום", "מתנה", "סבר", "כסיפא", "לה", "מילתא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «shmuel-(amora)» then atWords ["ושמואל", "סבר"] else
  []

theorem premise :
    witness «shmuel-(amora)» = [0] ∧
    atWords ["מעות", "מתנה"] = [2] ∧
    atWords ["שאין", "קידושין", "תופסין", "באחותו"] = [6] ∧
    atWords ["וגמר", "ונתן", "לשום", "מתנה"] = [10] := by decide

theorem analysis :
    witness «shmuel-(amora)» = [0] ∧
    atWords ["ונימא", "לה", "לשום", "מתנה"] = [14] ∧
    atWords ["כסיפא", "לה", "מילתא"] = [19] := by decide

end Talmud.GiftWithoutSayingSo
