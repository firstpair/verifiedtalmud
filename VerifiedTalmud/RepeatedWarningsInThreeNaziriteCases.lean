import VerifiedTalmud.Catalog
/-! 42a:14. Start with one chargeable episode. Count only further warnings followed by the relevant act. For any pair of the three categories compare counts at arbitrary numbers of additional episodes. -/
namespace Talmud.RepeatedWarningsInThreeNaziriteCases
open Catalog

def words : List String := ["מתני׳", "נזיר", "שהיה", "שותה", "יין", "כל", "היום", "אינו", "חייב", "אלא", "אחת", "אמרו", "לו", "אל", "תשתה", "אל", "תשתה", "והוא", "שותה", "חייב", "על", "כל", "אחת", "ואחת", "היה", "מגלח", "כל", "היום", "אינו", "חייב", "אלא", "אחת", "אמרו", "לו", "אל", "תגלח", "אל", "תגלח", "והוא", "מגלח", "חייב", "על", "כל", "אחת", "ואחת", "היה", "מטמא", "למתים", "כל", "היום", "אינו", "חייב", "אלא", "אחת", "אמרו", "לו", "אל", "תטמא", "אל", "תטמא", "והוא", "מטמא", "חייב", "על", "כל", "אחת", "ואחת:"]

inductive Act61 where | wine | shaving | impurity deriving DecidableEq
open Act61
abbrev counts61 (_act : Act61) (additional : Nat) := 1 + additional

theorem textualCase (n : Nat) :
    ((words.drop 3).take 8 = ["שותה", "יין", "כל", "היום", "אינו", "חייב", "אלא", "אחת"] ∧
     (words.drop 13).take 11 = ["אל", "תשתה", "אל", "תשתה", "והוא", "שותה", "חייב", "על", "כל", "אחת", "ואחת"]) ∧
    (counts61 wine 0 = 1 ∧ counts61 wine (n+1) = counts61 wine n + 1) := by
  refine ⟨by decide, ?_⟩
  unfold counts61
  omega

theorem consequence (a b : Act61) (n m : Nat) :
    ((words.drop 34).take 11 = ["אל", "תגלח", "אל", "תגלח", "והוא", "מגלח", "חייב", "על", "כל", "אחת", "ואחת"] ∧
     (words.drop 56).take 11 = ["אל", "תטמא", "אל", "תטמא", "והוא", "מטמא", "חייב", "על", "כל", "אחת", "ואחת:"]) ∧
    (counts61 a n = counts61 b m ↔ n = m) := by
  refine ⟨by decide, ?_⟩
  unfold counts61
  omega

end Talmud.RepeatedWarningsInThreeNaziriteCases
