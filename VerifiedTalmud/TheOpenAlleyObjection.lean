import VerifiedTalmud.Catalog
import VerifiedTalmud.ClosedAlleyPair
/-! 11b:21. Both schools in the mishna accept a post together with a beam. Apply the two tests from Rav Yehuda’s answer in 11b:22. The aligned objection assumes that this pair alone fails on an open alley under both Ḥananya and the first tanna. Hold the open-alley requirement fixed. Restricting scope leaves the two baraita opinions free to differ over which further construction is required. -/
namespace Talmud.TheOpenAlleyObjection
open Catalog

def words : List String := ["גמ׳", "כמאן", "דלא", "כחנניה", "ולא", "כתנא", "קמא"]

abbrev closed1641 := Talmud.ClosedAlleyPair.test «rav-yehudah-b-yechezkel»
abbrev conflict1641 (includesOpen adequateForOpen : Bool) := includesOpen && !adequateForOpen
def inPassage (p : Person) : Bool := [«hananyah»,«rav-yehudah-b-yechezkel»].contains p

theorem textualCase  :
    (inPassage «hananyah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 7 = ["גמ׳", "כמאן", "דלא", "כחנניה", "ולא", "כתנא", "קמא"]) ∧
    (closed1641 True True True ∧ closed1641 False True True ∧ conflict1641 true false = true) := by
  refine ⟨by decide, ?_⟩
  simp [closed1641,Talmud.ClosedAlleyPair.test,conflict1641]

theorem consequence (o : Bool) :
    (inPassage «hananyah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 2).take 5 = ["דלא", "כחנניה", "ולא", "כתנא", "קמא"]) ∧
    (conflict1641 o false = false ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TheOpenAlleyObjection
