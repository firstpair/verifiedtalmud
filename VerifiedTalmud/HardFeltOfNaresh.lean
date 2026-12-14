import VerifiedTalmud.Catalog
/-! 15a:1. The first flag records that the cloth is hard, the second that it mixes wool and linen; hard cloth may be sat on in any case. Soft cloth that mixes wool and linen may not be sat on; soft cloth of one fibre may. -/
namespace Talmud.HardFeltOfNaresh
open Catalog

def words : List String := ["אלא", "בקשין", "וכי", "הא", "דאמר", "רב", "הונא", "בריה", "דרב", "יהושע", "האי", "נמטא", "גמדא", "דנרש", "שריא"]

abbrev maySitOn (hard mixedFibres : Bool) := hard || !mixedFibres

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 5).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 10).take 5 = ["האי", "נמטא", "גמדא", "דנרש", "שריא"]) ∧
    (maySitOn true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 0).take 2 = ["אלא", "בקשין"]) ∧
    (maySitOn false true = false ∧ maySitOn false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HardFeltOfNaresh
