import VerifiedTalmud.Catalog
/-! 96a:11–13. Model the four-day examination separately from acquiring the animal. The ordinary later Passover is in the same month. The second Passover is the stated exception. Hold the Egyptian case fixed as the original and compare the month-based test with an unrestricted extension. -/
namespace Talmud.TheMonthAndTheSecondPassover
open Catalog

def paragraph11 : List String := ["ופסח", "דורות", "נמי", "הכתיב", "(שמות", "יג,", "ה)", "ועבדת", "את", "העבודה", "הזאת", "בחדש", "הזה", "שיהו", "כל", "עבודות", "חדש", "זה", "כזה"]
def paragraph12 : List String := ["אלא", "ההוא", "הזה", "למעוטי", "פסח", "שני", "דכוותיה"]
def paragraph13 : List String := ["אלא", "מעתה", "דכתיב", "(שמות", "יב,", "ח)", "ואכלו", "את", "הבשר", "בלילה", "הזה", "ה\"נ", "דזה", "נאכל", "בלילה", "ואין", "אחר", "נאכל", "בלילה", "אמר", "קרא", "ועבדת", "את", "העבודה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev inspect1873 (egypt second : Bool) := egypt || !second

theorem textualCase (e s : Bool) :
    ((words.drop 13).take 6 = ["שיהו", "כל", "עבודות", "חדש", "זה", "כזה"] ∧
     (words.drop 22).take 4 = ["למעוטי", "פסח", "שני", "דכוותיה"]) ∧
    (inspect1873 e s ≠ e ↔ e = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

theorem consequence (e s : Bool) :
    ((words.drop 7).take 6 = ["ועבדת", "את", "העבודה", "הזאת", "בחדש", "הזה"] ∧
     (words.drop 19).take 7 = ["אלא", "ההוא", "הזה", "למעוטי", "פסח", "שני", "דכוותיה"]) ∧
    (inspect1873 e s = false ↔ e = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

end Talmud.TheMonthAndTheSecondPassover
