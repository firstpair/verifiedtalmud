import VerifiedTalmud.Catalog
/-! 93a:3. The first flag marks vines under the roofed half; the second treats the roof edge as a partition coming down to the ground. With the roof edge counted as a partition, one may sow in the open half. -/
namespace Talmud.RoofEdgeAsAPartition
open Catalog

def words : List String := ["א\"ל", "רבה", "בר", "רב", "חנן", "לאביי", "ולא", "מצינו", "מחיצה", "לאיסור", "והתניא", "בית", "שחציו", "מקורה", "וחציו", "אינו", "מקורה", "גפנים", "כאן", "מותר", "לזרוע", "כאן"]

abbrev maySow (vinesUnderRoof roofEdgeDescends : Bool) := !vinesUnderRoof || roofEdgeDescends

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-chanan» then decide ((words.drop 1).take 4 = ["רבה", "בר", "רב", "חנן"]) else
  if p = «abaye» then decide ((words.drop 5).take 1 = ["לאביי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbah-b-rav-chanan» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 4 = ["ולא", "מצינו", "מחיצה", "לאיסור"]) ∧
    (maySow true false = false ∧ maySow false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbah-b-rav-chanan» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 17).take 5 = ["גפנים", "כאן", "מותר", "לזרוע", "כאן"]) ∧
    (maySow true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RoofEdgeAsAPartition
