import VerifiedTalmud.Catalog
/-! 76b:5. Count events in one fixed interval. The aligned mishna supplies the thirty-day minimum. Contrast physical absence with absence of intimacy over the same interval. Isolate this condition from other requirements. -/
namespace Talmud.ThirtyDaysDespiteVisits
open Catalog

def words : List String := ["ה\"ז", "גיטך", "כל", "זמן", "שאעבור", "וכו':", "והא", "לא", "עבר", "אמר", "רב", "הונא", "מאי", "פניך", "תשמיש", "ואמאי", "קרי", "ליה", "פניך", "לישנא", "מעליא", "נקט"]

abbrev satisfies (literal : Bool) (days visits intimacy : Nat) := 30 ≤ days ∧ (if literal then visits else intimacy) = 0

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 9).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (d v : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 6).take 3 = ["והא", "לא", "עבר"] ∧
     (words.drop 12).take 3 = ["מאי", "פניך", "תשמיש"]) ∧
    (satisfies false d v 0 ↔ 30 ≤ d) := by
  refine ⟨by decide, ?_⟩
  simp [satisfies]

theorem consequence (d v i : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 15).take 7 = ["ואמאי", "קרי", "ליה", "פניך", "לישנא", "מעליא", "נקט"]) ∧
    ((satisfies false d v i ∧ ¬ satisfies true d v i) ↔ 30 ≤ d ∧ i = 0 ∧ 0 < v) := by
  refine ⟨by decide, ?_⟩
  simp [satisfies]; omega

end Talmud.ThirtyDaysDespiteVisits
