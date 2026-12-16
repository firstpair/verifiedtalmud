import VerifiedTalmud.Catalog
/-! 31a:1. The preceding objection cites Rav Ḥisda against Rav Yehuda. For contradictions in secondary details the former accepts even in capital cases. The stricter reading restricts acceptance to monetary cases. The flags distinguish a secondary contradiction from a material one. The answer declines to treat different authorities as a single speaker. -/
namespace Talmud.OneAuthorityAgainstAnotherOnDiscrepancies
open Catalog

def words : List String := ["גברא", "אגברא", "קא", "רמית"]

abbrev accepts810 (strict capital secondary : Bool) := secondary && !(strict && capital)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 1 = ["גברא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 1 = ["אגברא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 4 = ["גברא", "אגברא", "קא", "רמית"]) ∧
    (accepts810 false c true ≠ accepts810 true c true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 4 = ["גברא", "אגברא", "קא", "רמית"]) ∧
    (accepts810 false false s = accepts810 true false s ∧ (accepts810 false true s ≠ accepts810 true true s ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OneAuthorityAgainstAnotherOnDiscrepancies
