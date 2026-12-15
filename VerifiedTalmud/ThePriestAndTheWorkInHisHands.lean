import VerifiedTalmud.Catalog
/-! 60a:4. True selects the work in his hands. Preserve both observations in the response. The proposed inference fails because visibility depends on its object. -/
namespace Talmud.ThePriestAndTheWorkInHisHands
open Catalog

def words : List String := ["ולרבי", "יהודה", "הא", "קא", "מיתחזי", "כהן", "נהי", "דכהן", "מיתחזי", "עבודה", "דבידו", "לא", "מיתחזי"]

abbrev seen (work : Bool) := !work

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ולרבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 7 = ["נהי", "דכהן", "מיתחזי", "עבודה", "דבידו", "לא", "מיתחזי"]) ∧
    (seen false = true ∧ seen true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 4 = ["הא", "קא", "מיתחזי", "כהן"] ∧
     (words.drop 9).take 4 = ["עבודה", "דבידו", "לא", "מיתחזי"]) ∧
    (v ≠ seen true ∨ v ≠ seen false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ThePriestAndTheWorkInHisHands
