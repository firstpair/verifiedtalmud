import VerifiedTalmud.Catalog
/-! 64b:1. Isolate the clause that describes giving the wine at the destination. Assume the same wine throughout and no earlier supply. Mere readiness to carry it cannot put it in hand during the circuit. -/
namespace Talmud.WineHandedOverAfterTheCircuit
open Catalog

def words : List String := ["הקפה", "ברגל", "אמר", "רבא", "דיקא", "נמי", "דקתני", "נותנין", "לו", "יין", "לנסך", "ולא", "קתני", "אומר", "לו", "נסך", "ש\"מ"]

abbrev reported := (words.drop 7).take 4
abbrev holdsDuring (givenBefore carries : Bool) := givenBefore && carries

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 11 = ["הקפה", "ברגל", "אמר", "רבא", "דיקא", "נמי", "דקתני", "נותנין", "לו", "יין", "לנסך"]) ∧
    (reported = ["נותנין","לו","יין","לנסך"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 6 = ["ולא", "קתני", "אומר", "לו", "נסך", "ש\"מ"]) ∧
    (holdsDuring false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WineHandedOverAfterTheCircuit
