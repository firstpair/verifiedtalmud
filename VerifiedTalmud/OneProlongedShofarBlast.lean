import VerifiedTalmud.Catalog
/-! 27a:3–4. The challenge concerns partial hearing. The answer counts an uninterrupted qualifying blast once regardless of how many standard durations it spans. Assume each separate blast meets the minimum. Their combined count exceeds that of the uninterrupted sound by one. -/
namespace Talmud.OneProlongedShofarBlast
open Catalog

def paragraph3 : List String := ["למימרא", "דכי", "שמע", "סוף", "תקיעה", "בלא", "תחילת", "תקיעה", "יצא", "וממילא", "תחילת", "תקיעה", "בלא", "סוף", "תקיעה", "יצא"]
def paragraph4 : List String := ["ת\"ש", "תקע", "בראשונה", "ומשך", "בשניה", "כשתים", "אין", "בידו", "אלא", "אחת", "אמאי", "תיסלק", "ליה", "בתרתי", "פסוקי", "תקיעתא", "מהדדי", "לא", "פסקינן"]

def words : List String := paragraph3 ++ paragraph4
abbrev units136 (intervals : Nat) := min intervals 1

theorem textualCase (n : Nat) :
    ((words.drop 3).take 5 = ["סוף", "תקיעה", "בלא", "תחילת", "תקיעה"] ∧
     (words.drop 10).take 5 = ["תחילת", "תקיעה", "בלא", "סוף", "תקיעה"] ∧
     (words.drop 19).take 7 = ["ומשך", "בשניה", "כשתים", "אין", "בידו", "אלא", "אחת"]) ∧
    (2 ≤ n → units136 n = 1 ∧ units136 n < n) := by
  refine ⟨by decide, ?_⟩
  unfold units136; omega

theorem consequence (a b : Nat) :
    ((words.drop 30).take 5 = ["פסוקי", "תקיעתא", "מהדדי", "לא", "פסקינן"]) ∧
    (0 < a → 0 < b → units136 a + units136 b = units136 (a+b) + 1) := by
  refine ⟨by decide, ?_⟩
  unfold units136; omega

end Talmud.OneProlongedShofarBlast
