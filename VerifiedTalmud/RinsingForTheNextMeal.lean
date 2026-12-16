import VerifiedTalmud.Catalog
/-! 118a:6. Number evening, morning, noon and the late meal from zero to three. A bowl qualifies when some later meal remains in this four-meal sequence. The possibility of drinking remains throughout Shabbat. Compare the four moments directly after those meals. -/
namespace Talmud.RinsingForTheNextMeal
open Catalog

def words : List String := ["ת\"ר", "קערות", "שאכל", "בהן", "ערבית", "מדיחן", "לאכול", "בהן", "שחרית", "שחרית", "מדיחן", "לאכול", "בהן", "בצהרים", "בצהרים", "מדיחן", "לאכול", "בהן", "במנחה", "מן", "המנחה", "ואילך", "שוב", "אינו", "מדיח", "אבל", "כוסות", "וקיתוניות", "וצלוחיות", "מדיח", "והולך", "כל", "היום", "כולו", "לפי", "שאין", "קבע", "לשתיה"]

abbrev rinse872 (drink : Bool) (meal : Nat) := drink = true ∨ meal < 3

theorem textualCase (n : Nat) :
    ((words.drop 1).take 8 = ["קערות", "שאכל", "בהן", "ערבית", "מדיחן", "לאכול", "בהן", "שחרית"] ∧
     (words.drop 19).take 6 = ["מן", "המנחה", "ואילך", "שוב", "אינו", "מדיח"]) ∧
    (rinse872 false n ↔ ∃ next, n < next ∧ next ≤ 3) := by
  refine ⟨by decide, ?_⟩
  simp [rinse872]
  constructor
  · intro h
    exact ⟨3, h, Nat.le_refl _⟩
  · rintro ⟨m,h,k⟩
    omega

theorem consequence (n : Nat) :
    ((words.drop 25).take 13 = ["אבל", "כוסות", "וקיתוניות", "וצלוחיות", "מדיח", "והולך", "כל", "היום", "כולו", "לפי", "שאין", "קבע", "לשתיה"]) ∧
    (n ≤ 3 → (rinse872 true n ∧ ¬ rinse872 false n ↔ n = 3)) := by
  refine ⟨by decide, ?_⟩
  simp [rinse872] <;> omega

end Talmud.RinsingForTheNextMeal
