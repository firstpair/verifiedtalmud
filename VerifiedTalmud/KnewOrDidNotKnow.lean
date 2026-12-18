import VerifiedTalmud.Catalog
/-! 15a:10–12. The three proposed differences are listed in order. Three. -/
namespace Talmud.KnewOrDidNotKnow
open Catalog

def paragraph10 : List String := ["הכיר", "בה", "ולא", "הכיר", "בה", "איכא", "בינייהו"]
def paragraph11 : List String := ["ואיבעית", "אימא", "כנס", "ולבסוף", "גירש", "איכא", "בינייהו"]
def paragraph12 : List String := ["איבעית", "אימא", "יש", "תנאי", "בביאה", "איכא", "בינייהו"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev differences2337 : List String := ["knew", "married then divorced", "condition in intercourse"]

theorem textualCase  :
    ((words.drop 0).take 7 = ["הכיר", "בה", "ולא", "הכיר", "בה", "איכא", "בינייהו"]) ∧
    (differences2337.head? = some "knew") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 7 = ["איבעית", "אימא", "יש", "תנאי", "בביאה", "איכא", "בינייהו"]) ∧
    (differences2337.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KnewOrDidNotKnow
