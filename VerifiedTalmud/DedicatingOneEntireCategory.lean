import VerifiedTalmud.Catalog
/-! 28a:5–6. Count holdings left after dedication in the three kinds here. Requiring a remainder in each implies something is left, but even a large remainder in land need not preserve any labor. The possible use of hired land and the livelihood rationale for labor and land motivate distinct omissions. Exhibit both omissions for every positive stock size. -/
namespace Talmud.DedicatingOneEntireCategory
open Catalog

def paragraph5 : List String := ["וצריכא", "דאי", "כתב", "רחמנא", "מכל", "אשר", "לו", "הוה", "אמינא", "כל", "דאית", "ליה", "לא", "לחרים", "אבל", "מין", "אחד", "ליחרמיה", "כוליה", "כתב", "רחמנא", "מאדם", "ולא", "כל", "אדם"]
def paragraph6 : List String := ["ואי", "כתב", "רחמנא", "מאדם", "דלא", "סגיא", "ליה", "בלא", "עבודה", "אבל", "שדה", "סגיא", "ליה", "בדיסתורן", "ואי", "אשמעינן", "הני", "תרתי", "משום", "דהכא", "חיותא", "והכא", "חיותא", "אבל", "מטלטלין", "ליחרמינהו", "כולהו", "צריכי"]

def words : List String := paragraph5 ++ paragraph6
def retains (labor land goods : Nat) := 0 < labor ∧ 0 < land ∧ 0 < goods
def someLeft (labor land goods : Nat) := 0 < labor + land + goods

theorem textualCase (a b c : Nat) :
    ((words.drop 4).take 3 = ["מכל", "אשר", "לו"] ∧
     (words.drop 14).take 5 = ["אבל", "מין", "אחד", "ליחרמיה", "כוליה"] ∧
     (words.drop 21).take 4 = ["מאדם", "ולא", "כל", "אדם"]) ∧
    ((retains a b c → someLeft a b c) ∧ (0 < b → someLeft 0 b c ∧ ¬ retains 0 b c)) := by
  refine ⟨by decide, ?_⟩
  unfold retains someLeft
  omega

theorem consequence (n : Nat) :
    ((words.drop 34).take 5 = ["אבל", "שדה", "סגיא", "ליה", "בדיסתורן"] ∧
     (words.drop 48).take 5 = ["אבל", "מטלטלין", "ליחרמינהו", "כולהו", "צריכי"]) ∧
    (0 < n → (someLeft n 0 n ∧ ¬ retains n 0 n) ∧ (someLeft n n 0 ∧ ¬ retains n n 0)) := by
  refine ⟨by decide, ?_⟩
  unfold retains someLeft
  omega

end Talmud.DedicatingOneEntireCategory
