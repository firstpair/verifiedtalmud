import VerifiedTalmud.Catalog
/-! 97b:1. Assume the riddle’s parentage and no unrelated impediment. The father had a relationship with the mother. Rami bar Hama distinguishes Judah’s restriction from the view that requires prior marriage to create the bar. Hold the paternal relationship fixed. Vary whether the father married the speaker’s mother. -/
namespace Talmud.ThePaternalHalfBrotherRiddle
open Catalog

def words : List String := ["אח", "מאב", "ולא", "מאם", "והוא", "בעלה", "דאם", "ואנא", "ברתה", "דאנתתיה", "אמר", "רמי", "בר", "חמא", "דלא", "כר'", "יהודה", "דמתני'"]

abbrev possible1871 (strict married : Bool) := !(strict || married)

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 11).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 2 = ["כר'", "יהודה"]) else
  false

theorem textualCase (s m : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 7 = ["אח", "מאב", "ולא", "מאם", "והוא", "בעלה", "דאם"] ∧
     (words.drop 14).take 4 = ["דלא", "כר'", "יהודה", "דמתני'"]) ∧
    (possible1871 s m = true ↔ s = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 3 = ["ואנא", "ברתה", "דאנתתיה"]) ∧
    (possible1871 true m ≠ possible1871 false m ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ThePaternalHalfBrotherRiddle
