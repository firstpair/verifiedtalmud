import VerifiedTalmud.Catalog
/-! 73b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TenPriestsConcern
open Catalog

def words : List String := ["אמר", "רבא", "(השתא", "דאמור", "רבנן", "לא", "ניקרב)", "גזירה", "שמא", "יבאו", "י'", "כהנים", "בבת", "אחת", "ויקרבו"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["אמר", "רבא"] else
  []

theorem premise :
    witness «rava» = [0] ∧
    atWords ["דאמור", "רבנן", "לא", "ניקרב)"] = [3] ∧
    atWords ["גזירה", "שמא", "יבאו"] = [7] := by decide

theorem analysis :
    witness «rava» = [0] ∧
    atWords ["י'", "כהנים", "בבת", "אחת", "ויקרבו"] = [10] := by decide

end Talmud.TenPriestsConcern
