import VerifiedTalmud.Catalog
/-! 30b:11. Model the opening contrast as between the item’s priority and its specified quality. Fix the reading that the first item is at issue, leaving later refinements open. Record the actual descriptors of the first objects, white, silver and oil. All are distinct witnesses to the priority versus description conflict. -/
namespace Talmud.TheFirstItemAndTheMistakenDescription
open Catalog

def words : List String := ["מתני׳", "בית", "שמאי", "אומרים", "הקדש", "טעות", "הקדש"]

def context31ap1 : List String := ["וב\"ה", "אומרים", "אין", "הקדש", "כיצד", "אמר", "שור", "שחור", "שיצא", "מביתי", "ראשון", "הרי", "הוא", "הקדש", "ויצא", "לבן", "בית", "שמאי", "אומרים", "הקדש", "ובית", "הלל", "אומרים", "אינו", "הקדש", "דינר", "זהב", "שיעלה", "בידי", "ראשון", "הרי", "הוא", "הקדש", "ועלה", "של", "כסף", "בית", "שמאי", "אומרים", "הקדש", "ובית", "הלל", "אומרים", "אינו", "הקדש", "חבית", "של", "יין", "שתעלה", "בידי", "ראשונה", "הרי", "היא", "הקדש", "ועלתה", "של", "שמן", "בש\"א", "הקדש", "ובה\"א", "אינו", "הקדש:"]
inductive Example where
  | bull | coin | barrel
  deriving DecidableEq
def effective (shammai first description : Bool) := first && (description || shammai)
def discrepancy : Example → String
  | .bull => "לבן"
  | .coin => "כסף"
  | .barrel => "שמן"

theorem textualCase (first conforms : Bool) :
    ((words.drop 1).take 6 = ["בית", "שמאי", "אומרים", "הקדש", "טעות", "הקדש"]) ∧
    (((context31ap1.drop 0).take 4 = ["וב\"ה", "אומרים", "אין", "הקדש"]) ∧ (effective true first conforms ≠ effective false first conforms ↔ first = true ∧ conforms = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases first <;> cases conforms <;> decide

theorem consequence (x y : Example) :
    ((words.drop 4).take 3 = ["הקדש", "טעות", "הקדש"]) ∧
    (((context31ap1.drop 0).take 4 = ["וב\"ה", "אומרים", "אין", "הקדש"] ∧ (context31ap1.drop 6).take 10 = ["שור", "שחור", "שיצא", "מביתי", "ראשון", "הרי", "הוא", "הקדש", "ויצא", "לבן"] ∧ (context31ap1.drop 25).take 11 = ["דינר", "זהב", "שיעלה", "בידי", "ראשון", "הרי", "הוא", "הקדש", "ועלה", "של", "כסף"] ∧ (context31ap1.drop 45).take 12 = ["חבית", "של", "יין", "שתעלה", "בידי", "ראשונה", "הרי", "היא", "הקדש", "ועלתה", "של", "שמן"]) ∧ ((discrepancy x = discrepancy y ↔ x = y) ∧ effective true true false = true ∧ effective false true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.TheFirstItemAndTheMistakenDescription
