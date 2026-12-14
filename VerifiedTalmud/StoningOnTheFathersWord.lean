import VerifiedTalmud.Catalog
/-! 63b:10. He is believed for her status but she is not stoned on his word; the flag marks a capital consequence. The court stones her on the father’s word. -/
namespace Talmud.StoningOnTheFathersWord
open Catalog

def words : List String := ["איבעיא", "להו", "מהו", "לסקול", "על", "ידו", "רב", "אמר", "אין", "סוקלין", "ורב", "אסי", "אמר", "סוקלין"]

abbrev credibleFor (sage : Person) (capital : Bool) : Bool := !capital || decide (sage = «rav-assi»)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 2 = ["רב", "אמר"]) else
  if p = «rav-assi» then decide ((words.drop 10).take 2 = ["ורב", "אסי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 6).take 4 = ["רב", "אמר", "אין", "סוקלין"]) ∧
    (credibleFor «rav» false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 10).take 4 = ["ורב", "אסי", "אמר", "סוקלין"]) ∧
    (credibleFor «rav-assi» true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StoningOnTheFathersWord
