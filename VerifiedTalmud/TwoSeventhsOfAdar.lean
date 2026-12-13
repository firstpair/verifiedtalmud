import VerifiedTalmud.Catalog
/-! 13b:15. The account supplies the seventh of Adar for both the death and birth of Moses. The day of the month therefore cannot separate the two anniversaries. Every initial segment of Adar that includes the date of Moses’ death includes his birthday as well. The result compares anniversaries, without identifying the two historical years. -/
namespace Talmud.TwoSeventhsOfAdar
open Catalog

def words : List String := ["הפיל", "פור", "הוא", "הגורל", "תנא", "כיון", "שנפל", "פור", "בחודש", "אדר", "שמח", "שמחה", "גדולה", "אמר", "נפל", "לי", "פור", "בירח", "שמת", "בו", "משה", "ולא", "היה", "יודע", "שבשבעה", "באדר", "מת", "ובשבעה", "באדר", "נולד"]

def dates (death birth : Nat) := death = 7 ∧ birth = 7

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 20).take 1 = ["משה"]) else
  false

theorem textualCase (d b : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 17).take 4 = ["בירח", "שמת", "בו", "משה"] ∧
     (words.drop 24).take 6 = ["שבשבעה", "באדר", "מת", "ובשבעה", "באדר", "נולד"]) ∧
    (dates d b → d=b ∧ d-b=0) := by
  refine ⟨by decide, ?_⟩
  unfold dates
  omega

theorem consequence (d b t : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 5).take 5 = ["כיון", "שנפל", "פור", "בחודש", "אדר"] ∧
     (words.drop 24).take 6 = ["שבשבעה", "באדר", "מת", "ובשבעה", "באדר", "נולד"]) ∧
    (dates d b → (d ≤ t ↔ b ≤ t)) := by
  refine ⟨by decide, ?_⟩
  unfold dates
  omega

end Talmud.TwoSeventhsOfAdar
