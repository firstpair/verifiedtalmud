import VerifiedTalmud.Catalog
/-! 109b:19. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.SaulBeforeAndAfter
open Catalog

def words : List String := ["שהרי", "שאול", "ברח", "ממנה", "וכשעלה", "בקש", "להרוג", "את", "דוד"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «king-saul» then atWords ["שאול"] else
  if p = «king-david» then atWords ["דוד"] else
  []

theorem premise :
    witness «king-saul» = [1] ∧
    atWords ["שאול", "ברח", "ממנה"] = [1] ∧
    atWords ["וכשעלה"] = [4] := by decide

theorem analysis :
    witness «king-saul» = [1] ∧
    witness «king-david» = [8] ∧
    atWords ["וכשעלה", "בקש", "להרוג", "את", "דוד"] = [4] := by decide

end Talmud.SaulBeforeAndAfter
