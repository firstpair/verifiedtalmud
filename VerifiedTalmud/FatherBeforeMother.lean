import VerifiedTalmud.Catalog
/-! 28a:29–30. Count the son and his mother as owing honor to the father, and the son alone as owing it to the mother. Count the son and his father as owing honor to the teacher. -/
namespace Talmud.FatherBeforeMother
open Catalog

def paragraph29 : List String := ["האב", "קודם", "לאם", "בכל", "מקום", "יכול", "מפני", "שכיבוד", "האב", "קודם", "על", "כיבוד", "האם", "ת\"ל", "(ויקרא", "יט,", "ג)", "איש", "אמו", "ואביו", "תיראו", "מלמד", "ששניהם", "שקולין", "אבל", "אמרו", "חכמים", "האב", "קודם", "לאם", "בכל", "מקום", "מפני", "שהוא", "ואמו", "חייבין", "בכבוד", "אביו"]
def paragraph30 : List String := ["וכן", "בתלמוד", "תורה", "אם", "זכה", "הבן", "לפני", "הרב", "הרב", "קודם", "את", "האב", "בכל", "מקום", "מפני", "שהוא", "ואביו", "חייבין", "בכבוד", "רבו:"]

def words : List String := paragraph29 ++ paragraph30


theorem textualCase (f m : Nat) :
    ((words.drop 32).take 6 = ["מפני", "שהוא", "ואמו", "חייבין", "בכבוד", "אביו"]) ∧
    (f = 2 → m = 1 → m < f) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r f : Nat) :
    ((words.drop 52).take 6 = ["מפני", "שהוא", "ואביו", "חייבין", "בכבוד", "רבו:"]) ∧
    (r = 2 → f = 1 → f < r) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FatherBeforeMother
