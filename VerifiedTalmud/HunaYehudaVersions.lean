import VerifiedTalmud.Catalog
/-! 137a:6. A true value denotes liable. The flag selects Rav Huna’s version. A false value denotes exempt. -/
namespace Talmud.HunaYehudaVersions
open Catalog

def words : List String := ["גמ׳", "רב", "הונא", "מתני", "חייב", "רב", "יהודה", "מתני", "פטור"]

abbrev teaches (huna : Bool) := huna

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 1 = ["הונא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 1 = ["יהודה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 1).take 8 = ["רב", "הונא", "מתני", "חייב", "רב", "יהודה", "מתני", "פטור"]) ∧
    (teaches a ≠ teaches b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 4 = ["רב", "יהודה", "מתני", "פטור"]) ∧
    (teaches false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HunaYehudaVersions
