import VerifiedTalmud.Catalog
/-! 70a:13–14. He derives it from the word “carcass”. The first flag marks a non-kosher bird, the second the derivation from that word. He uses it for the measure of eating, an olive-bulk. -/
namespace Talmud.RabbiYehudaAndRabbiMeirOnTheCarcass
open Catalog

def paragraph13 : List String := ["ורבי", "יהודה", "מנבלה", "נפקא", "ליה"]
def paragraph14 : List String := ["ורבי", "מאיר", "האי", "נבלה", "מאי", "עביד", "לה", "לשיעור", "אכילה", "בכזית"]

def words : List String := paragraph13 ++ paragraph14
abbrev birdCarcassImpure (nonKosherBird derivedFromCarcass : Bool) : Bool := !(nonKosherBird && derivedFromCarcass)
abbrev measureMet (eats : Bool) (olives : Nat) : Bool := eats && decide (olives ≥ 1)
abbrev deriver : Person := «rabbi-yehudah-b-ilai»
abbrev measurer : Person := «rabbi-meir»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ורבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 5).take 2 = ["ורבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 5 = ["ורבי", "יהודה", "מנבלה", "נפקא", "ליה"]) ∧
    (deriver = «rabbi-yehudah-b-ilai» ∧ birdCarcassImpure true true = false ∧ birdCarcassImpure false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 3 = ["לשיעור", "אכילה", "בכזית"]) ∧
    (measurer = «rabbi-meir» ∧ measureMet true 1 = true ∧ measureMet true 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiYehudaAndRabbiMeirOnTheCarcass
