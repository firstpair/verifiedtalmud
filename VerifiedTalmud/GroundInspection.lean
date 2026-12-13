import VerifiedTalmud.Catalog
/-! 57b:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.GroundInspection
open Catalog

def words : List String := ["גמ׳", "אמר", "שמואל", "בדקה", "קרקע", "עולם", "וישבה", "עליה", "ומצאה", "דם", "עליה", "טהורה", "שנאמר", "(ויקרא", "טו,", "יט)", "בבשרה", "עד", "שתרגיש", "בבשרה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «shmuel-(amora)» then atWords ["שמואל"] else
  []

theorem ground :
    witness «shmuel-(amora)» = [2] ∧
    atWords ["בדקה", "קרקע", "עולם"] = [3] ∧
    atWords ["וישבה", "עליה"] = [6] ∧
    atWords ["ומצאה", "דם", "עליה", "טהורה"] = [8] := by decide

theorem feeling :
    witness «shmuel-(amora)» = [2] ∧
    atWords ["בבשרה"] = [16, 19] ∧
    atWords ["עד", "שתרגיש", "בבשרה"] = [17] := by decide

end Talmud.GroundInspection
