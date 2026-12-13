import VerifiedTalmud.Catalog
/-! 36b:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.PlacementAndIntent
open Catalog

def words : List String := ["אמר", "רבא", "תדע", "דפיגול", "לפני", "זריקה", "לא", "כלום", "הוא", "ואתיא", "זריקה", "וקבעה", "לה", "בפיגול"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  []

theorem premise :
    witness «rava» = [1] ∧
    atWords ["דפיגול", "לפני", "זריקה", "לא", "כלום", "הוא"] = [3] := by decide

theorem analysis :
    witness «rava» = [1] ∧
    atWords ["זריקה"] = [5, 10] ∧
    atWords ["ואתיא", "זריקה", "וקבעה", "לה", "בפיגול"] = [9] := by decide

end Talmud.PlacementAndIntent
