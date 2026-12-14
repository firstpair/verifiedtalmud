import VerifiedTalmud.Catalog
/-! 90b:10. True marks a roof and false a courtyard, for the place of origin and of destination. To another courtyard but not to a roof. -/
namespace Talmud.RoofsAndCourtyardsApart
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "כשתמצא", "לומר", "לדברי", "רבי", "מאיר", "גגין", "רשות", "לעצמן", "חצירות", "רשות", "לעצמן"]

abbrev carry (fromRoof toRoof : Bool) : Bool := fromRoof == toRoof

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יהודה", "כשתמצא"]) else
  if p = «rabbi-meir» then decide ((words.drop 6).take 3 = ["רבי", "מאיר", "גגין"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 8).take 3 = ["גגין", "רשות", "לעצמן"]) ∧
    (carry true true = true ∧ carry true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 3 = ["חצירות", "רשות", "לעצמן"]) ∧
    (carry false false = true ∧ carry false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RoofsAndCourtyardsApart
