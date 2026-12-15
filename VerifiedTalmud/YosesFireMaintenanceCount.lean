import VerifiedTalmud.Catalog
/-! 45a:10. Assume separate arrangements for the two uses and allow any further count. Hold every other arrangement fixed and add Rabbi Yosei’s dedicated maintenance fire. -/
namespace Talmud.YosesFireMaintenanceCount
open Catalog

def words : List String := ["דכולי", "עלמא", "מיהת", "תרתי", "אית", "להו", "מנלן", "אמר", "קרא", "(ויקרא", "ו,", "ב)", "היא", "העולה", "על", "מוקדה", "על", "המזבח", "כל", "הלילה", "זו", "מערכה", "גדולה", "ואש", "המזבח", "תוקד", "בו", "זו", "מערכה", "שניה", "של", "קטורת", "ורבי", "יוסי", "קיום", "האש", "מנא", "ליה", "נפקא", "ליה", "מוהאש", "על", "המזבח", "תוקד", "בו"]

abbrev countFires (maintenance : Bool) (other : Nat) := 2 + (if maintenance then 1 else 0) + other

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 32).take 2 = ["ורבי", "יוסי"]) else
  false

theorem textualCase (m : Bool) (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 6 = ["דכולי", "עלמא", "מיהת", "תרתי", "אית", "להו"] ∧
     (words.drop 20).take 3 = ["זו", "מערכה", "גדולה"] ∧
     (words.drop 27).take 5 = ["זו", "מערכה", "שניה", "של", "קטורת"]) ∧
    (2 ≤ countFires m n) := by
  refine ⟨by decide, ?_⟩
  unfold countFires
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 32).take 6 = ["ורבי", "יוסי", "קיום", "האש", "מנא", "ליה"] ∧
     (words.drop 40).take 5 = ["מוהאש", "על", "המזבח", "תוקד", "בו"]) ∧
    (countFires true n = countFires false n + 1) := by
  refine ⟨by decide, ?_⟩
  simp [countFires] <;> omega

end Talmud.YosesFireMaintenanceCount
