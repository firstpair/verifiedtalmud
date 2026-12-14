import VerifiedTalmud.Catalog
/-! 5a:16–17. The first flag says leaven still exists; the second that the Paschal lamb is being slaughtered. The verse forbids slaughtering while leaven remains. The number is the count of hours completed in the day of the fourteenth. The verse refers to the time of slaughter, after six hours, not to each man’s own slaughter. -/
namespace Talmud.NotSlaughteringOverLeaven
open Catalog

def paragraph16 : List String := ["רבא", "אמר", "מהכא", "(שמות", "לד,", "כה)", "לא", "תשחט", "על", "חמץ", "דם", "זבחי", "לא", "תשחט", "הפסח", "ועדיין", "חמץ", "קיים"]
def paragraph17 : List String := ["ואימא", "כל", "חד", "וחד", "כי", "שחיט", "זמן", "שחיטה", "אמר", "רחמנא"]

def words : List String := paragraph16 ++ paragraph17
abbrev slaughterForbidden (leavenExists slaughtering : Bool) : Bool := leavenExists && slaughtering
abbrev slaughterStart : Nat := 6
abbrev leavenMustBeGone (hour : Nat) : Prop := slaughterStart ≤ hour

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "אמר", "מהכא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 6 = ["לא", "תשחט", "הפסח", "ועדיין", "חמץ", "קיים"]) ∧
    (slaughterForbidden l true = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (h : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 24).take 4 = ["זמן", "שחיטה", "אמר", "רחמנא"]) ∧
    (leavenMustBeGone h ↔ h ≥ 6) := by
  refine ⟨by decide, ?_⟩
  unfold leavenMustBeGone slaughterStart
  omega

end Talmud.NotSlaughteringOverLeaven
