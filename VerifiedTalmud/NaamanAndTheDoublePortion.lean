import VerifiedTalmud.Catalog
/-! 7b:12. One revival is already counted. The interpretation counts Naaman’s recovery by analogy as a second event. The account invokes the comparison concerning Miriam. It adds one by analogy without requiring a second literal revival. -/
namespace Talmud.NaamanAndTheDoublePortion
open Catalog

def words : List String := ["אלא", "במה", "איקיים", "כדאמר", "ר'", "יוחנן", "שריפא", "צרעת", "נעמן", "שהיא", "שקולה", "כמת", "שנאמר", "(במדבר", "יב,", "יב)", "אל", "נא", "תהי", "כמת"]

abbrev count343 (includeCure : Bool) := 1 + includeCure.toNat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["ר'", "יוחנן"]) else
  if p = «naaman» then decide ((words.drop 8).take 1 = ["נעמן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «naaman» = true ∧
     (words.drop 3).take 9 = ["כדאמר", "ר'", "יוחנן", "שריפא", "צרעת", "נעמן", "שהיא", "שקולה", "כמת"]) ∧
    (count343 c = 2 ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «naaman» = true ∧
     (words.drop 16).take 4 = ["אל", "נא", "תהי", "כמת"]) ∧
    (count343 true = count343 false + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NaamanAndTheDoublePortion
