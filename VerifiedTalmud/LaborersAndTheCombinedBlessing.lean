import VerifiedTalmud.Catalog
/-! 16a:18–19. Count the three principal sections, merging Jerusalem into the land blessing for the shortened form. Compare meal compensation with wage labor when the employer joins them. -/
namespace Talmud.LaborersAndTheCombinedBlessing
open Catalog

def paragraph18 : List String := ["והתניא", "הפועלים", "שהיו", "עושים", "מלאכה", "אצל", "בעל", "הבית", "קורין", "ק\"ש", "ומתפללין", "ואוכלין", "פתן", "ואין", "מברכים", "לפניה", "אבל", "מברכין", "לאחריה", "שתים", "כיצד", "ברכה", "ראשונה", "כתקונה", "שניה", "פותח", "בברכת", "הארץ", "וכוללין", "בונה", "ירושלים", "בברכת", "הארץ"]
def paragraph19 : List String := ["במה", "דברים", "אמורים", "בעושין", "בשכרן", "אבל", "עושין", "בסעודתן", "או", "שהיה", "בעל", "הבית", "מיסב", "עמהן", "מברכין", "כתיקונה:"]

def words : List String := paragraph18 ++ paragraph19
abbrev shortened (mealPay host : Bool) := !mealPay && !host
abbrev sections (mealPay host : Bool) : Nat := if shortened mealPay host then 2 else 3

theorem textualCase (h : Bool) :
    ((words.drop 17).take 3 = ["מברכין", "לאחריה", "שתים"] ∧
     (words.drop 28).take 5 = ["וכוללין", "בונה", "ירושלים", "בברכת", "הארץ"] ∧
     (words.drop 38).take 3 = ["אבל", "עושין", "בסעודתן"]) ∧
    (sections false h ≠ sections true h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (m : Bool) :
    ((words.drop 41).take 8 = ["או", "שהיה", "בעל", "הבית", "מיסב", "עמהן", "מברכין", "כתיקונה:"]) ∧
    (sections m true = 3 ∧ (sections m false = 2 ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.LaborersAndTheCombinedBlessing
