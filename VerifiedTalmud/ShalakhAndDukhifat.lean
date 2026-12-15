import VerifiedTalmud.Catalog
/-! 63a:3. Rav Yehuda (rav-yehudah-b-yechezkel): the shalakh is the bird that draws fish from the sea, and the dukhifat is the one whose comb is bent. The flag marks the bent comb. A baraita adds that the dukhifat brought the shamir to the Temple. The flags mark the bent comb and the baraita. -/
namespace Talmud.ShalakhAndDukhifat
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "שלך", "זה", "השולה", "דגים", "מן", "הים", "דוכיפת", "שהודו", "כפות", "תניא", "נמי", "הכי", "דוכיפת", "שהודו", "כפות", "וזהו", "שהביא", "שמיר", "לבית", "המקדש"]

abbrev bird (p : Person) (comb : Bool) : String := if p = «rav-yehudah-b-yechezkel» then (if comb then "dukhifat" else "shalakh") else "unknown"
abbrev broughtShamir (comb baraita : Bool) : Bool := comb && baraita

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 9 = ["אמר", "רב", "יהודה", "שלך", "זה", "השולה", "דגים", "מן", "הים"]) ∧
    (bird «rav-yehudah-b-yechezkel» false = "shalakh" ∧ bird «rav-yehudah-b-yechezkel» true = "dukhifat") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 15).take 8 = ["דוכיפת", "שהודו", "כפות", "וזהו", "שהביא", "שמיר", "לבית", "המקדש"]) ∧
    (broughtShamir true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ShalakhAndDukhifat
