import VerifiedTalmud.Catalog
/-! 103a:4. Use a common quantity scale with egg denoting the fuel needed for an easily cooked egg. Improvement requires only a positive amount. Compare the two quantity tests while holding all other conditions fixed. -/
namespace Talmud.GatheringForImprovementOrFuel
open Catalog

def words : List String := ["מתני׳", "החורש", "כל", "שהוא", "המנכש", "והמקרסם", "והמזרד", "כל", "שהוא", "חייב", "המלקט", "עצים", "אם", "לתקן", "כל", "שהן", "אם", "להיסק", "כדי", "לבשל", "ביצה", "קלה", "המלקט", "עשבים", "אם", "לתקן", "כל", "שהוא", "אם", "לבהמה", "כמלא", "פי", "הגדי:"]

abbrev timber65 (improve : Bool) (amount egg : Nat) := 0 < amount ∧ (improve = true ∨ egg ≤ amount)

theorem textualCase (n e : Nat) :
    ((words.drop 10).take 12 = ["המלקט", "עצים", "אם", "לתקן", "כל", "שהן", "אם", "להיסק", "כדי", "לבשל", "ביצה", "קלה"]) ∧
    ((timber65 true n e ∧ ¬ timber65 false n e) ↔ 0 < n ∧ n < e) := by
  refine ⟨by decide, ?_⟩
  simp [timber65] <;> omega

theorem consequence (n e : Nat) :
    ((words.drop 12).take 4 = ["אם", "לתקן", "כל", "שהן"] ∧
     (words.drop 16).take 6 = ["אם", "להיסק", "כדי", "לבשל", "ביצה", "קלה"]) ∧
    (timber65 false n e → timber65 true n e) := by
  refine ⟨by decide, ?_⟩
  simp [timber65] <;> omega

end Talmud.GatheringForImprovementOrFuel
