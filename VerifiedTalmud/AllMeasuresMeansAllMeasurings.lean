import VerifiedTalmud.Catalog
/-! 90a:6–7. The flag marks reading “measures” as measurings, the number counts the heaped vessels. On Rabbi Meir’s view only one vessel was heaped, so read literally the mishna fails. Rav Ḥisda says the mishna follows Rabbi Meir and “all measures” means all measurings, so the statement holds even with a single heaped vessel. -/
namespace Talmud.AllMeasuresMeansAllMeasurings
open Catalog

def paragraph6 : List String := ["גמ׳", "מני", "אי", "רבי", "מאיר", "חד", "גדוש", "הוה", "אי", "רבנן", "חדא", "ומחוק", "הוה"]
def paragraph7 : List String := ["אמר", "רב", "חסדא", "לעולם", "רבי", "מאיר", "ומאי", "כל", "מדות", "כל", "מדידות:"]

def words : List String := paragraph6 ++ paragraph7
abbrev allHeaped (readAsMeasurings : Bool) (heapedVessels : Nat) : Bool := readAsMeasurings || decide (heapedVessels ≥ 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 3 = ["אי", "רבי", "מאיר"]) else
  if p = «rav-chisda» then decide ((words.drop 13).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 2).take 6 = ["אי", "רבי", "מאיר", "חד", "גדוש", "הוה"]) ∧
    (allHeaped false 1 = false ∧ allHeaped false 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 19).take 5 = ["ומאי", "כל", "מדות", "כל", "מדידות:"]) ∧
    (allHeaped true 1 = true ∧ allHeaped true 1 ≠ allHeaped false 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AllMeasuresMeansAllMeasurings
