import VerifiedTalmud.Catalog
/-! 31b:2. One later dispute is matched with one earlier dispute. The alignment within the pairs is the model’s choice. The proposal is only raised here. Its fate is decided in the continuation. -/
namespace Talmud.TwoPairsOfDisputants
open Catalog

def words : List String := ["לימא", "רבא", "ורב", "נחמן", "בפלוגתא", "דרב", "הונא", "ורב", "חסדא", "קמיפלגי"]

abbrev later (p : Person) : Option Person := if p = «rava» then some «rav-huna» else if p = «rav-nachman-b-yaakov» then some «rav-chisda» else none

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 1 = ["נחמן"]) else
  if p = «rav-huna» then decide ((words.drop 6).take 1 = ["הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 8).take 1 = ["חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 0).take 4 = ["לימא", "רבא", "ורב", "נחמן"]) ∧
    (later «rava» ≠ later «rav-nachman-b-yaakov») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 4).take 6 = ["בפלוגתא", "דרב", "הונא", "ורב", "חסדא", "קמיפלגי"]) ∧
    (later «rava» = some «rav-huna» ∧ later «rav-nachman-b-yaakov» = some «rav-chisda» ∧ «rav-huna» ≠ «rav-chisda») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoPairsOfDisputants
