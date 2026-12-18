import VerifiedTalmud.Catalog
/-! 34a:6. Number the six contributions in performance order. Count contributions made from the arrival of fire onward. The first arrangement has fire at the outset. Moving it to the last step changes liability at every earlier position. -/
namespace Talmud.WhenTheFireArrivesInTheSequence
open Catalog

def words : List String := ["תניא", "אחד", "מביא", "את", "האור", "ואחד", "מביא", "את", "העצים", "ואחד", "שופת", "את", "הקדרה", "ואחד", "מביא", "את", "המים", "ואחד", "נותן", "בתוכו", "תבלין", "ואחד", "מגיס", "כולן", "חייבין", "והתניא", "אחרון", "חייב", "וכולן", "פטורין", "לא", "קשיא", "הא", "דאייתי", "אור", "מעיקרא", "הא", "דאייתי", "אור", "לבסוף"]

abbrev liable1360 (fireStep workerStep : Nat) := fireStep ≤ workerStep ∧ workerStep ≤ 6

theorem textualCase (i : Nat) :
    ((words.drop 23).take 2 = ["כולן", "חייבין"] ∧
     (words.drop 26).take 4 = ["אחרון", "חייב", "וכולן", "פטורין"]) ∧
    (liable1360 6 i ↔ i = 6) := by
  refine ⟨by decide, ?_⟩
  unfold liable1360
  omega

theorem consequence (i : Nat) :
    ((words.drop 32).take 8 = ["הא", "דאייתי", "אור", "מעיקרא", "הא", "דאייתי", "אור", "לבסוף"]) ∧
    ((liable1360 1 i ∧ ¬ liable1360 6 i) ↔ 1 ≤ i ∧ i < 6) := by
  refine ⟨by decide, ?_⟩
  unfold liable1360
  omega

end Talmud.WhenTheFireArrivesInTheSequence
