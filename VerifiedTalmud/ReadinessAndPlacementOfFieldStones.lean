import VerifiedTalmud.Catalog
/-! 69a:7–8. Assume readiness and vary actual placement. The fence arrangement is irrelevant to this reading. Hold readiness fixed again. For fence stones the Sages require arrangement for the fence. -/
namespace Talmud.ReadinessAndPlacementOfFieldStones
open Catalog

def paragraph7 : List String := ["אבל", "לא", "מכר", "את", "האבנים", "שאינן", "לצרכה:", "לר\"מ", "דלא", "מתקנן", "לרבנן", "דלא", "מחתן"]
def paragraph8 : List String := ["ולעולא", "דאמר", "אבנים", "הסדורות", "לגדר", "לר'", "מאיר", "דלא", "מתקנן", "לרבנן", "דלא", "סדרן:"]

def words : List String := paragraph7 ++ paragraph8
abbrev excludedMeir (ready : Bool) := !ready
abbrev excludedSages (fence placed arranged : Bool) := !(if fence then arranged else placed)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 7).take 1 = ["לר\"מ"]) else
  if p = «ulla» then decide ((words.drop 13).take 1 = ["ולעולא"]) else
  false

theorem textualCase (p a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 7).take 6 = ["לר\"מ", "דלא", "מתקנן", "לרבנן", "דלא", "מחתן"]) ∧
    (excludedMeir true ≠ excludedSages false p a ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem consequence (p a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 13).take 5 = ["ולעולא", "דאמר", "אבנים", "הסדורות", "לגדר"] ∧
     (words.drop 19).take 6 = ["מאיר", "דלא", "מתקנן", "לרבנן", "דלא", "סדרן:"]) ∧
    (excludedMeir true ≠ excludedSages true p a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.ReadinessAndPlacementOfFieldStones
