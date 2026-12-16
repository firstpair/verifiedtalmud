import VerifiedTalmud.Catalog
/-! 41b:1. Distinguish intact strings from a worn-out garment. On the narrower reading the garment’s condition does not waive the requirement that the strings be unbroken. Both readings can explain transfer from a worn garment. Only intact strings on a still usable garment separate them. -/
namespace Talmud.TransferringFringesFromAWornGarment
open Catalog

def words : List String := ["ובלבד", "שלא", "תהא", "מופסקת", "שמעת", "מינה", "מתירין", "מבגד", "לבגד", "דילמא", "דאי", "בלאי"]

abbrev narrow179 (intact worn : Bool) := intact && worn

theorem textualCase (i : Bool) :
    ((words.drop 0).take 4 = ["ובלבד", "שלא", "תהא", "מופסקת"] ∧
     (words.drop 9).take 3 = ["דילמא", "דאי", "בלאי"]) ∧
    (narrow179 i true = i ∧ narrow179 false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i w : Bool) :
    ((words.drop 4).take 8 = ["שמעת", "מינה", "מתירין", "מבגד", "לבגד", "דילמא", "דאי", "בלאי"]) ∧
    (narrow179 i w ≠ i ↔ i = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases w <;> decide

end Talmud.TransferringFringesFromAWornGarment
