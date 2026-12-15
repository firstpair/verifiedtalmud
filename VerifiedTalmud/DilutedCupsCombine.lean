import VerifiedTalmud.Catalog
/-! 110b:15. Rav Yehuda reports it in the name of Shmuel (the Amora). Any diluted drink counts toward an even or odd number of cups; the flag marks dilution and the number counts cups. -/
namespace Talmud.DilutedCupsCombine
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "כל", "המזוג", "מצטרף"]

abbrev counted (diluted : Bool) (cups : Nat) : Nat := if diluted then cups else 0
abbrev speaker : Person := «rav-yehudah-b-yechezkel»
abbrev source : Person := «shmuel-(amora)»

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"]) ∧
    (speaker = «rav-yehudah-b-yechezkel» ∧ source = «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 3 = ["כל", "המזוג", "מצטרף"]) ∧
    (counted true 2 = 2 ∧ counted true 3 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DilutedCupsCombine
