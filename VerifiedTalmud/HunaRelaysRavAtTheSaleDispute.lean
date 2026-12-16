import VerifiedTalmud.Catalog
/-! 64b:11. The first name is the transmitter and the second the authority. The ruling in favor of the Rabbis follows on 65a. Only the final occurrence stands alone. The title in the first name precedes Huna. -/
namespace Talmud.HunaRelaysRavAtTheSaleDispute
open Catalog

def words : List String := ["איתמר", "רב", "הונא", "אמר", "רב"]

abbrev chain131 := [(words.drop 1).take 2, words.drop 4]

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 4).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["איתמר", "רב", "הונא", "אמר", "רב"]) ∧
    (chain131 = [["רב","הונא"],["רב"]]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 1).take 4 = ["רב", "הונא", "אמר", "רב"]) ∧
    (chain131.reverse ≠ chain131 ∧ chain131.map List.length = [2,1]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HunaRelaysRavAtTheSaleDispute
