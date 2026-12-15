import VerifiedTalmud.Catalog
/-! 6a:2–4. Index the two recited triples from one through six. Continue numbering after the six accepted forms. Lack of proof here leaves the others open. -/
namespace Talmud.BetrothalTriplesAndTheTakenFormula
open Catalog

def paragraph2 : List String := ["ת\"ר", "הרי", "את", "אשתי", "הרי", "את", "ארוסתי", "הרי", "את", "קנויה", "לי", "מקודשת", "הרי", "את", "שלי", "הרי", "את", "ברשותי", "הרי", "את", "זקוקה", "לי", "מקודשת", "וליתנינהו", "כולהו", "כחדא", "תנא", "תלת", "תלת", "שמעינהו", "וגרסינהו"]
def paragraph3 : List String := ["איבעיא", "להו", "מיוחדת", "לי", "מהו", "מיועדת", "לי", "מהו", "עזרתי", "מהו", "נגדתי", "מהו", "עצורתי", "מהו", "צלעתי", "מהו", "סגורתי", "מהו", "תחתי", "מהו", "תפושתי", "מהו", "לקוחתי", "מהו"]
def paragraph4 : List String := ["פשוט", "מיהא", "חדא", "דתניא", "האומר", "לקוחתי", "הרי", "זו", "מקודשת", "משום", "שנאמר", "(דברים", "כד,", "א)", "כי", "יקח", "איש", "אשה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev established (position : Nat) := (1 ≤ position ∧ position ≤ 6) ∨ position = 16

theorem textualCase (n : Nat) :
    ((words.drop 26).take 5 = ["תנא", "תלת", "תלת", "שמעינהו", "וגרסינהו"]) ∧
    (1 ≤ n → n ≤ 3 → established n ∧ established (n+3)) := by
  refine ⟨by decide, ?_⟩
  unfold established
  omega

theorem consequence (n : Nat) :
    ((words.drop 53).take 2 = ["לקוחתי", "מהו"] ∧
     (words.drop 59).take 5 = ["האומר", "לקוחתי", "הרי", "זו", "מקודשת"]) ∧
    (7 ≤ n → n ≤ 16 → (established n ↔ n = 16)) := by
  refine ⟨by decide, ?_⟩
  unfold established
  omega

end Talmud.BetrothalTriplesAndTheTakenFormula
