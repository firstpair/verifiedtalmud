import VerifiedTalmud.Catalog
/-! 28a:11. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.AbayeRabbinicConcern
open Catalog

def words : List String := ["והא", "אין", "אמו", "חוששת", "לכל", "דבר", "קאמר", "אמר", "אביי", "אינה", "חוששת", "לכל", "דבר", "מדאורייתא", "אבל", "מדרבנן", "חוששת", "והא", "קרא", "קאמר", "מדרבנן", "וקרא", "אסמכתא", "בעלמא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abaye» then atWords ["אביי"] else
  []

theorem contrast :
    witness «abaye» = [8] ∧
    atWords ["אינה", "חוששת", "לכל", "דבר", "מדאורייתא"] = [9] ∧
    atWords ["אבל", "מדרבנן", "חוששת"] = [14] := by decide

theorem support :
    witness «abaye» = [8] ∧
    atWords ["מדרבנן"] = [15, 20] ∧
    atWords ["וקרא", "אסמכתא", "בעלמא"] = [21] := by decide

end Talmud.AbayeRabbinicConcern
