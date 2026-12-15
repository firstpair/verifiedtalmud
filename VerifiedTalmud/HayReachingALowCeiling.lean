import VerifiedTalmud.Catalog
/-! 79a:18. He reads it as a house only ten handbreadths high: hay ten handbreadths high then reaches the ceiling, so nothing follows about partitions that stop short of the ceiling. Carrying is permitted when the hay is at least ten handbreadths high and reaches the ceiling; in a house ten handbreadths high, hay of nine does not suffice. -/
namespace Talmud.HayReachingALowCeiling
open Catalog

def words : List String := ["ורב", "הונא", "בריה", "דרב", "יהושע", "אמר", "אפילו", "תימא", "בבית", "עשרה"]

abbrev reachesCeiling (hay house : Nat) : Bool := decide (house ≤ hay)
abbrev carryPermitted (hay house : Nat) : Bool := decide (10 ≤ hay) && reachesCeiling hay house

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 0).take 5 = ["ורב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 6).take 2 = ["אפילו", "תימא"]) ∧
    (h = 10 → reachesCeiling 10 h = true) := by
  refine ⟨by decide, ?_⟩
  intro e
  subst e
  decide

theorem consequence (h : Nat) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 8).take 2 = ["בבית", "עשרה"]) ∧
    (h = 10 → carryPermitted 9 h = false) := by
  refine ⟨by decide, ?_⟩
  intro e
  subst e
  decide

end Talmud.HayReachingALowCeiling
