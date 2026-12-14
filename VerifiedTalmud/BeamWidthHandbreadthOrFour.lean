import VerifiedTalmud.Catalog
/-! 4b:19–20. Let j and a be the widths in handbreadths given by Rav Yosef and Abaye. This is the proposal opened with “shall we say”. It is not the conclusion. -/
namespace Talmud.BeamWidthHandbreadthOrFour
open Catalog

def paragraph19 : List String := ["אלא", "רחבו", "בכמה", "רב", "יוסף", "אמר", "טפח", "אביי", "אמר", "ארבעה"]
def paragraph20 : List String := ["לימא", "בהא", "קא", "מיפלגי", "דמאן", "דאמר", "טפח", "קסבר", "מותר", "להשתמש", "תחת", "הקורה"]

def words : List String := paragraph19 ++ paragraph20
abbrev widthNeeded (mayUseUnderBeam : Bool) : Nat := if mayUseUnderBeam then 1 else 4

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 3 = ["רב", "יוסף", "אמר"]) else
  if p = «abaye» then decide ((words.drop 7).take 2 = ["אביי", "אמר"]) else
  false

theorem textualCase (j a : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 7 = ["רב", "יוסף", "אמר", "טפח", "אביי", "אמר", "ארבעה"]) ∧
    (j = 1 → a = 4 → a - j = 3 ∧ a = 4 * j) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 8 = ["דמאן", "דאמר", "טפח", "קסבר", "מותר", "להשתמש", "תחת", "הקורה"]) ∧
    (widthNeeded m = 1 ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BeamWidthHandbreadthOrFour
