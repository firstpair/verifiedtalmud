import VerifiedTalmud.Catalog
/-! 25a:1–2. The first flag marks that a verse was needed to include her, the second that she is married to him. Since a verse was needed to include the yevama, she is not his full wife. Shmuel is the Amora, Rabbi Yoshiya the Tanna. View 0 holds she loses her marriage contract without warning, view 1 that a warning is needed so that she can mend her ways. The flag marks a warning. -/
namespace Talmud.YevamaAndTheWarningBeforeSeclusion
open Catalog

def paragraph1 : List String := ["ושמואל", "אמר", "אנא", "דאמרי", "אפילו", "לרבי", "יאשיה", "מדאיצטריך", "קרא", "לרבוייה", "מכלל", "דלאו", "אשתו", "היא", "כלל"]
def paragraph2 : List String := ["איבעיא", "להו", "עוברת", "על", "דת", "צריכה", "התראה", "להפסידה", "כתובתה", "או", "אינה", "צריכה", "מי", "אמרינן", "כיון", "דעוברת", "על", "דת", "היא", "לא", "בעיא", "התראה", "או", "דלמא", "תיבעי", "התראה", "דאי", "הדרה", "בה", "תיהדר", "בה"]

def words : List String := paragraph1 ++ paragraph2
abbrev fullWife (needsInclusion married : Bool) : Bool := married && !needsInclusion
abbrev losesKetubba (view : Nat) (warned : Bool) : Bool := if view = 0 then true else warned

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ושמואל"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 5).take 2 = ["לרבי", "יאשיה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 7).take 8 = ["מדאיצטריך", "קרא", "לרבוייה", "מכלל", "דלאו", "אשתו", "היא", "כלל"]) ∧
    (fullWife true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 17).take 7 = ["עוברת", "על", "דת", "צריכה", "התראה", "להפסידה", "כתובתה"]) ∧
    (losesKetubba 0 w = true ∧ losesKetubba 1 w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.YevamaAndTheWarningBeforeSeclusion
