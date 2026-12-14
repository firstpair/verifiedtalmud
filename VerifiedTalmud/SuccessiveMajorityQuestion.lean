import VerifiedTalmud.Catalog
/-! 68b:19–20. Model two disjoint portions in integer units with no overlap in time. Compare the proposed tests without selecting an answer to the question. Assume two positive disjoint portions of a whole. Exhibit a split at half the total and one additional unit whenever the whole has at least two units. -/
namespace Talmud.SuccessiveMajorityQuestion
open Catalog

def paragraph19 : List String := ["איבעיא", "להו", "לדברי", "האומר", "אין", "לידה", "לאברים", "הוציא", "העובר", "את", "ידו", "והחזירה", "וחזר", "והוציא", "את", "ידו", "והחזירה", "עד", "שהשלימו", "לרובו", "מהו", "מי", "אמרינן", "הא", "נפק", "ליה", "רובא", "או", "דלמא", "כיון", "דהדר", "הדר"]
def paragraph20 : List String := ["אם", "תמצי", "לומר", "כיון", "דהדר", "הדר", "הוציא", "עובר", "את", "ידו", "וחתכה", "וחזר", "והוציא", "את", "ידו", "וחתכה", "עד", "שהשלימו", "לרובו", "מהו", "מי", "אמרינן", "הא", "נפיק", "ליה", "רובא", "או", "דלמא", "רובא", "בבת", "אחת", "בעינן"]

def words : List String := paragraph19 ++ paragraph20
def cumulative (n a b : Nat) := n < 2*(a+b)
def together (n a b : Nat) := n < 2*max a b

theorem textualCase (n a b : Nat) :
    ((words.drop 17).take 4 = ["עד", "שהשלימו", "לרובו", "מהו"] ∧
     (words.drop 58).take 6 = ["או", "דלמא", "רובא", "בבת", "אחת", "בעינן"]) ∧
    ((cumulative n a b ∧ ¬ together n a b) ↔ a ≤ n/2 ∧ b ≤ n/2 ∧ n/2 < a+b) := by
  refine ⟨by decide, ?_⟩
  unfold cumulative together
  omega

theorem consequence (n : Nat) :
    ((words.drop 52).take 6 = ["מי", "אמרינן", "הא", "נפיק", "ליה", "רובא"] ∧
     (words.drop 60).take 4 = ["רובא", "בבת", "אחת", "בעינן"]) ∧
    ((∃ a b, 0 < a ∧ 0 < b ∧ a+b ≤ n ∧ cumulative n a b ∧ ¬ together n a b) ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨a,b,x,y,z,_⟩
    omega
  · intro h
    refine ⟨n/2,1,?_,?_,?_,?_,?_⟩ <;> first | omega | (unfold cumulative; omega) | (unfold together; omega)

end Talmud.SuccessiveMajorityQuestion
