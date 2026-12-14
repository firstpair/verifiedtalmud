import VerifiedTalmud.Catalog
/-! 80b:1. Six kav to the se’a is assumed and is not stated in the line. Three kav is half of it. Abaye reads the baraita of leveled measures. Then the sixteenth is a full added se’a. -/
namespace Talmud.SixteenLeveledBarley
open Catalog

def words : List String := ["שש", "עשרה", "שעורים", "חייב", "הא", "שלשת", "קבין", "פטור", "תרגמה", "אביי", "במחיקתא"]

abbrev liable (leveled addedSeah : Bool) := leveled && addedSeah

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 8).take 2 = ["תרגמה", "אביי"]) else
  false

theorem textualCase (k s b : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 8 = ["שש", "עשרה", "שעורים", "חייב", "הא", "שלשת", "קבין", "פטור"]) ∧
    (k = 3 → s = 6 → b = 16 → 2 * k = s ∧ k < s ∧ b - 1 = 15) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 3 = ["תרגמה", "אביי", "במחיקתא"]) ∧
    (liable l a = true ↔ l = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> decide

end Talmud.SixteenLeveledBarley
