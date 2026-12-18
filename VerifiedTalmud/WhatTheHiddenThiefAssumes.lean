import VerifiedTalmud.Catalog
import VerifiedTalmud.WhoIsARobber
/-! 79b:8. Continue his answer to his students in 79b:7. Use the prior comparison of regard for human observers and for their Maker. Equal disregard does not produce this asymmetry. Isaiah, the Psalm referring to the God of Jacob, and Ezekiel illustrate concealment and denial. Treat acknowledging either perception as recognition in this limited model. Describe only the attitude attributed to the thief. -/
namespace Talmud.WhatTheHiddenThiefAssumes
open Catalog

def words : List String := ["כביכול", "עשה", "עין", "של", "מטה", "כאילו", "אינה", "רואה", "ואוזן", "של", "מטה", "כאילו", "אינה", "שומעת", "שנאמר", "(ישעיהו", "כט,", "טו)", "הוי", "המעמיקים", "מה'", "לסתיר", "עצה", "והיה", "במחשך", "מעשיהם", "וגו'", "וכתיב", "(תהלים", "צד,", "ז)", "ויאמרו", "לא", "יראה", "יה", "ולא", "יבין", "אלהי", "יעקב", "וכתיב", "(יחזקאל", "ט,", "ט)", "כי", "[אמרו]", "עזב", "ה'", "את", "הארץ", "ואין", "ה'", "רואה"]

abbrev disparity1505 := Talmud.WhoIsARobber.treatedMoreSeverely
abbrev disregards1505 (sight hearing : Bool) := !sight && !hearing

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 0).take 2 = ["כביכול", "עשה"]) else
  if p = «isaiah» then decide ((words.drop 15).take 1 = ["(ישעיהו"]) else
  if p = «jacob» then decide ((words.drop 38).take 1 = ["יעקב"]) else
  if p = «ezekiel» then decide ((words.drop 40).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase (h d : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «isaiah» = true ∧
     inPassage «jacob» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 0).take 14 = ["כביכול", "עשה", "עין", "של", "מטה", "כאילו", "אינה", "רואה", "ואוזן", "של", "מטה", "כאילו", "אינה", "שומעת"]) ∧
    (disparity1505 h d = true ↔ h = true ∧ h ≠ d) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

theorem consequence (s h : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «isaiah» = true ∧
     inPassage «jacob» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 18).take 5 = ["הוי", "המעמיקים", "מה'", "לסתיר", "עצה"] ∧
     (words.drop 35).take 4 = ["ולא", "יבין", "אלהי", "יעקב"] ∧
     (words.drop 49).take 3 = ["ואין", "ה'", "רואה"]) ∧
    (disparity1505 true (s || h) = disregards1505 s h) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

end Talmud.WhatTheHiddenThiefAssumes
