import VerifiedTalmud.Catalog
/-! 45a:13–14. The first flag says the gentiles came for lives, the second that the town is near the border. If they came for lives, one goes out armed and desecrates Shabbat; if only for money, not. Near the border one goes out armed even if they came only for straw and stubble. -/
namespace Talmud.SiegeOverMoneyOrOverLives
open Catalog

def paragraph13 : List String := ["תניא", "נמי", "הכי", "נכרים", "שצרו", "וכו'", "במה", "דברים", "אמורים", "כשבאו", "על", "עסקי", "ממון", "אבל", "באו", "על", "עסקי", "נפשות", "יוצאין", "עליהן", "בכלי", "זיינן", "ומחללין", "עליהן", "את", "השבת"]
def paragraph14 : List String := ["ובעיר", "הסמוכה", "לספר", "אפילו", "לא", "באו", "על", "עסקי", "נפשות", "אלא", "על", "עסקי", "תבן", "וקש", "יוצאין", "עליהן", "בכלי", "זיינן", "ומחללין", "עליהן", "את", "השבת"]

def words : List String := paragraph13 ++ paragraph14
abbrev goOutArmed (aboutLives borderTown : Bool) : Bool := aboutLives || borderTown

theorem textualCase (b : Bool) :
    ((words.drop 14).take 8 = ["באו", "על", "עסקי", "נפשות", "יוצאין", "עליהן", "בכלי", "זיינן"]) ∧
    (goOutArmed true b = true ∧ goOutArmed false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (l : Bool) :
    ((words.drop 26).take 9 = ["ובעיר", "הסמוכה", "לספר", "אפילו", "לא", "באו", "על", "עסקי", "נפשות"]) ∧
    (goOutArmed l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SiegeOverMoneyOrOverLives
