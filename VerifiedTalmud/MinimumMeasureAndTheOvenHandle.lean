import VerifiedTalmud.Catalog
/-! 26a:18–20. Require a linear measure and failure below it for this list. Measure in subdivisions and compare a projection one unit short of the boundary. -/
namespace Talmud.MinimumMeasureAndTheOvenHandle
open Catalog

def paragraph18 : List String := ["טפח", "קאמרינן", "טפח", "על", "טפח", "לא", "קאמרינן"]
def paragraph19 : List String := ["והא", "איכא", "אבן", "היוצא", "מן", "התנור", "טפח", "ומן", "הכירה", "שלש", "אצבעות", "חבור"]
def paragraph20 : List String := ["כי", "קאמרינן", "היכא", "דבציר", "מטפח", "לא", "חזי", "אבל", "הכא", "כ\"ש", "דבציר", "מטפח", "יד", "תנור", "הוא"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev belongsInList (linear usableBelow : Bool) := linear && !usableBelow
abbrev ovenHandle (size unit : Nat) := 0 < size ∧ size ≤ unit

theorem textualCase (l b : Bool) :
    ((words.drop 0).take 7 = ["טפח", "קאמרינן", "טפח", "על", "טפח", "לא", "קאמרינן"] ∧
     (words.drop 21).take 5 = ["היכא", "דבציר", "מטפח", "לא", "חזי"]) ∧
    (belongsInList l b = true ↔ l = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> decide

theorem consequence (u : Nat) :
    ((words.drop 9).take 5 = ["אבן", "היוצא", "מן", "התנור", "טפח"] ∧
     (words.drop 28).take 6 = ["כ\"ש", "דבציר", "מטפח", "יד", "תנור", "הוא"]) ∧
    (ovenHandle (u-1) u ↔ 2 ≤ u) := by
  refine ⟨by decide, ?_⟩
  unfold ovenHandle
  omega

end Talmud.MinimumMeasureAndTheOvenHandle
