import VerifiedTalmud.Catalog
/-! 86b:16. Record the chain in report order. The second Rav is the source rather than part of the transmitter’s name. Assume the alternatives on Ketubot 87a:1. Rav addresses stewardship and the second report addresses partial payment. Compare applicability alone. -/
namespace Talmud.TheOathReportedByYehudaInRavsName
open Catalog

def words : List String := ["גמ׳", "שבועה", "מאי", "עבידתה", "אמר", "רב", "יהודה", "אמר", "רב"]

abbrev chain := [«rav-yehudah-b-yechezkel»,«rav»]
abbrev closing := words.drop 4

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 8).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 1).take 3 = ["שבועה", "מאי", "עבידתה"] ∧
     (words.drop 4).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"]) ∧
    (chain.Nodup ∧ closing = ["אמר","רב","יהודה","אמר","רב"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (steward partialPaid : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 1).take 3 = ["שבועה", "מאי", "עבידתה"]) ∧
    ((steward && !partialPaid || !steward && partialPaid) = true ↔ steward ≠ partialPaid) := by
  refine ⟨by decide, ?_⟩
  cases steward <;> cases partialPaid <;> decide

end Talmud.TheOathReportedByYehudaInRavsName
