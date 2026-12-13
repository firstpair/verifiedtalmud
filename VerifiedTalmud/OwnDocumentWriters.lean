import VerifiedTalmud.Catalog
/-! 21a:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.OwnDocumentWriters
open Catalog

def words : List String := ["אמר", "רב", "אשי", "מאי", "קושיא", "דלמא", "גברא", "שאני", "דידע", "לאקנויי", "אלא", "אמר", "רב", "אשי", "מהכא", "אשה", "כותבת", "את", "גיטה", "והאיש", "כותב", "את", "שוברו", "שאין", "קיום", "הגט", "אלא", "בחותמיו"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-ashi» then atWords ["רב", "אשי"] else
  []

theorem turn :
    witness «rav-ashi» = [1, 12] ∧
    atWords ["גברא", "שאני", "דידע", "לאקנויי"] = [6] ∧
    atWords ["אלא", "אמר", "רב", "אשי", "מהכא"] = [10] := by decide

theorem writers :
    witness «rav-ashi» = [1, 12] ∧
    atWords ["אשה", "כותבת", "את", "גיטה"] = [15] ∧
    atWords ["והאיש", "כותב", "את", "שוברו"] = [19] ∧
    atWords ["שאין", "קיום", "הגט", "אלא", "בחותמיו"] = [23] := by decide

end Talmud.OwnDocumentWriters
