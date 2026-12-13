import VerifiedTalmud.Catalog
/-! 80b:1. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoSalesReports
open Catalog

def words : List String := ["משום", "רווח", "ביתא", "אבל", "לזבוני", "לא", "יהודה", "מר", "בר", "מרימר", "משמיה", "דרבא", "אמר", "מה", "שעשה", "עשוי", "רב", "פפא", "אמר", "משמי'", "דרבא", "לא", "עשה", "ולא", "כלום"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["דרבא"] else
  if p = «rav-pappa» then atWords ["רב", "פפא"] else
  []

theorem reports :
    witness «rava» = [11, 20] ∧
    witness «rav-pappa» = [16] ∧
    atWords ["דרבא"] = [11, 20] ∧
    atWords ["רב", "פפא", "אמר"] = [16] := by decide

theorem contrast :
    witness «rava» = [11, 20] ∧
    witness «rav-pappa» = [16] ∧
    atWords ["מה", "שעשה", "עשוי"] = [13] ∧
    atWords ["לא", "עשה", "ולא", "כלום"] = [21] := by decide

end Talmud.TwoSalesReports
