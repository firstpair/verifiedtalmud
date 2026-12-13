import VerifiedTalmud.Catalog
/-! 9a:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.VowCompletions
open Catalog

def words : List String := ["גמ׳", "ודלמא", "הכי", "קאמר", "כנדרי", "רשעים", "לא", "נדרנא", "אמר", "שמואל", "באומר", "כנדרי", "רשעים", "הריני", "עלי", "והימנו", "הריני", "בנזירות", "עלי", "בקרבן", "הימנו", "בשבועה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «shmuel-(amora)» then atWords ["שמואל"] else
  []

theorem negation :
    witness «shmuel-(amora)» = [9] ∧
    atWords ["כנדרי", "רשעים"] = [4, 11] ∧
    atWords ["לא", "נדרנא"] = [6] ∧
    atWords ["הריני", "עלי", "והימנו"] = [13] := by decide

theorem three :
    witness «shmuel-(amora)» = [9] ∧
    atWords ["הריני", "בנזירות"] = [16] ∧
    atWords ["עלי", "בקרבן"] = [18] ∧
    atWords ["הימנו", "בשבועה"] = [20] := by decide

end Talmud.VowCompletions
