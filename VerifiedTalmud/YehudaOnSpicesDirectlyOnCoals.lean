import VerifiedTalmud.Catalog
/-! 22b:16. False denotes prohibition in the Festival discussion of smoking fruit. The aligned edition identifies Rav Yehuda. Only direct placement on a coal receives a ruling here. The earthenware case follows on the next page. -/
namespace Talmud.YehudaOnSpicesDirectlyOnCoals
open Catalog

def words : List String := ["א\"ר", "יהודה", "על", "גבי", "גחלת", "אסור"]

abbrev ruling389 (direct : Bool) : Option Bool := if direct then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 2 = ["א\"ר", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 6 = ["א\"ר", "יהודה", "על", "גבי", "גחלת", "אסור"]) ∧
    (ruling389 true = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 2).take 4 = ["על", "גבי", "גחלת", "אסור"]) ∧
    ((ruling389 d).isSome = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.YehudaOnSpicesDirectlyOnCoals
