import VerifiedTalmud.Catalog
/-! 20a:8. Use the supplied explanation of Ravina’s example. The person is inside and holds the second tithe outside on a reed. Leave Ravina unnumbered. Hold the holder inside with the reed in hand. Compare physical location alone to the attributed entry. -/
namespace Talmud.ReedAcrossTheJerusalemBoundary
open Catalog

def words : List String := ["רבינא", "אמר", "כגון", "דנקיט", "ליה", "בקניא", "ותפשוט", "בעיא", "דרב", "פפא:"]

abbrev counted (fruitInside holderInside onReed : Bool) := fruitInside || (holderInside && onReed)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 8).take 2 = ["דרב", "פפא:"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 6 = ["רבינא", "אמר", "כגון", "דנקיט", "ליה", "בקניא"]) ∧
    (counted false true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 6).take 4 = ["ותפשוט", "בעיא", "דרב", "פפא:"]) ∧
    (counted f true true ≠ f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ReedAcrossTheJerusalemBoundary
