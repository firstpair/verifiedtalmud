import VerifiedTalmud.Catalog
/-! 29a:14. Under Ulla’s stated allocation, none of an unspecified dedication remains for Temple repairs when the two shares exhaust the property. Giving each lot entirely to the priests yields the same combined priestly and repair shares as allocating the whole together. -/
namespace Talmud.UllaUnspecifiedProperty
open Catalog

def words : List String := ["אמר", "עולא", "אי", "הואי", "התם", "הוה", "יהיבנא", "כולהו", "לכהנים", "אלמא", "קסבר", "עולא", "סתם", "חרמים", "לכהנים"]

def allocate (total priests repair : Nat) := priests + repair = total ∧ priests = total

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  false

theorem textualCase (n p r : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 5).take 4 = ["הוה", "יהיבנא", "כולהו", "לכהנים"] ∧
     (words.drop 12).take 3 = ["סתם", "חרמים", "לכהנים"]) ∧
    (allocate n p r ↔ p = n ∧ r = 0) := by
  refine ⟨by decide, ?_⟩
  unfold allocate
  omega

theorem consequence (a b p q r s : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 9).take 6 = ["אלמא", "קסבר", "עולא", "סתם", "חרמים", "לכהנים"]) ∧
    (allocate a p r → allocate b q s → allocate (a + b) (p + q) (r + s)) := by
  refine ⟨by decide, ?_⟩
  unfold allocate
  omega

end Talmud.UllaUnspecifiedProperty
