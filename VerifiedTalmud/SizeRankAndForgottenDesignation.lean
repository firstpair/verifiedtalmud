import VerifiedTalmud.Catalog
/-! 108b:19. Restrict the count to two or three and number the animals in ascending size. Second is largest for two and middle for three. For either a forgotten personal designation or a forgotten paternal instruction the largest is taken. Compare this with the two unspecified cases. -/
namespace Talmud.SizeRankAndForgottenDesignation
open Catalog

def words : List String := ["מתני׳", "האומר", "אחד", "מכבשי", "הקדש", "ואחד", "משורי", "הקדש", "והיו", "לו", "שנים", "הגדול", "שבהן", "הקדש", "שלשה", "בינוני", "שבהם", "הקדש", "פירשתי", "ואיני", "יודע", "מה", "שפירשתי", "או", "שאמר", "לי", "אבא", "ואיני", "יודע", "מה", "הגדול", "שבהן", "הקדש:"]

abbrev rank121 (count : Nat) (forgot : Bool) := if forgot then count else 2

theorem textualCase  :
    ((words.drop 8).take 10 = ["והיו", "לו", "שנים", "הגדול", "שבהן", "הקדש", "שלשה", "בינוני", "שבהם", "הקדש"]) ∧
    (rank121 2 false = 2 ∧ rank121 3 false + 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 18).take 5 = ["פירשתי", "ואיני", "יודע", "מה", "שפירשתי"] ∧
     (words.drop 23).take 10 = ["או", "שאמר", "לי", "אבא", "ואיני", "יודע", "מה", "הגדול", "שבהן", "הקדש:"]) ∧
    (2 ≤ n → n ≤ 3 → (rank121 n true ≠ rank121 n false ↔ n = 3)) := by
  refine ⟨by decide, ?_⟩
  simp [rank121]; omega

end Talmud.SizeRankAndForgottenDesignation
