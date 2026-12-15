import VerifiedTalmud.Catalog
/-! 102b:1. Five pairs, one on top of another. First flag: the rabbis saw it worn; second: there were several pairs. The rabbis saw Rav Yehuda wearing several layered slippers. -/
namespace Talmud.RavYehudaInFivePairsOfShoes
open Catalog

def words : List String := ["ומי", "איכא", "כי", "האי", "גוונא", "אין", "דחזיוה", "רבנן", "לרב", "יהודה", "דנפק", "בחמשא", "זוזי", "מוקי", "לשוקא"]

abbrev pairs : Nat := 5
abbrev layered (seenWorn manyPairs : Bool) : Bool := seenWorn && manyPairs

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 2 = ["לרב", "יהודה"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 10).take 5 = ["דנפק", "בחמשא", "זוזי", "מוקי", "לשוקא"]) ∧
    (pairs = 5 ∧ (k < pairs → k ≤ 4)) := by
  refine ⟨by decide, ?_⟩
  unfold pairs
  omega

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 4 = ["דחזיוה", "רבנן", "לרב", "יהודה"]) ∧
    (layered true true = true ∧ layered s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavYehudaInFivePairsOfShoes
