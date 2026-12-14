import VerifiedTalmud.Catalog
/-! 47a:2. The objection ties the derivation to the father’s power to sell her. A true flag records that power. This is the proposal raised against the teaching Rav Huna reports from Rav, not the conclusion. -/
namespace Talmud.DaughtersEarnings
open Catalog

def words : List String := ["במעשה", "ידיה:", "מנלן", "דאמר", "רב", "הונא", "אמר", "רב", "מנין", "שמעשה", "הבת", "לאב", "שנאמר", "(שמות", "כא,", "ז)", "וכי", "ימכור", "איש", "את", "בתו", "לאמה", "מה", "אמה", "מעשה", "ידיה", "לרבה", "אף", "בת", "מעשה", "ידיה", "לאביה", "ואימא", "הני", "מילי", "קטנה", "דמצי", "מזבן", "לה", "אבל", "נערה", "דלא", "מצי", "מזבן", "לה", "מעשה", "ידיה", "דידה", "הוו"]

abbrev fatherGets (canSell : Bool) := canSell

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 5).take 1 = ["הונא"]) else
  if p = «rav» then decide ((words.drop 6).take 3 = ["אמר", "רב", "מנין"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 22).take 10 = ["מה", "אמה", "מעשה", "ידיה", "לרבה", "אף", "בת", "מעשה", "ידיה", "לאביה"]) ∧
    (fatherGets c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 39).take 10 = ["אבל", "נערה", "דלא", "מצי", "מזבן", "לה", "מעשה", "ידיה", "דידה", "הוו"]) ∧
    (fatherGets false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DaughtersEarnings
