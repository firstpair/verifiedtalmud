import VerifiedTalmud.Catalog
/-! 53b:13. Use the aligned explanation that the tightly fastened pouch is unlikely to fall. Hold the other conditions fixed and isolate the risk of retrieval after a loose pouch falls. -/
namespace Talmud.TightnessOfTheUdderPouch
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "לא", "קשיא", "הא", "דמיהדק", "הא", "דלא", "מיהדק"]

abbrev fallConcern (tight : Bool) := !tight
abbrev pouchAllowed (tight : Bool) := !(fallConcern tight)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "יהודה", "לא", "קשיא"] ∧
     (words.drop 5).take 2 = ["הא", "דמיהדק"]) ∧
    (fallConcern true = false ∧ pouchAllowed true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 7).take 3 = ["הא", "דלא", "מיהדק"]) ∧
    (pouchAllowed t = false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TightnessOfTheUdderPouch
