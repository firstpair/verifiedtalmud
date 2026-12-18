import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 30b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.AvinObjectionAndReply
open Catalog

def words : List String := ["מתיב", "רבי", "אבין", "שחט", "את", "הוושט", "למטה", "ואת", "הקנה", "למעלה", "או", "את", "הוושט", "למעלה", "ואת", "הקנה", "למטה", "שחיטתו", "כשרה", "אמאי", "והא", "ליכא", "שחיטה", "מפורעת"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-avin-unspecified» then atWords ["מתיב", "רבי", "אבין"] else
  []

theorem premise :
    witness «rabbi-avin-unspecified» = [0] ∧
    atWords ["למטה", "ואת", "הקנה", "למעלה"] = [6] ∧
    atWords ["למעלה", "ואת", "הקנה", "למטה"] = [13] ∧
    atWords ["שחיטתו", "כשרה"] = [17] := by decide

theorem analysis :
    witness «rabbi-avin-unspecified» = [0] ∧
    atWords ["אמאי", "והא", "ליכא", "שחיטה", "מפורעת"] = [19] := by decide

end Talmud.AvinObjectionAndReply
