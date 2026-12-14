import VerifiedTalmud.Catalog
/-! 77a:10–13. The flags record that each source has the feature that the union involves a transgression. The second source lacks it. The flag records that the man is not part of the general congregation. The passage goes on to challenge this inference. -/
namespace Talmud.CommonSideDaughter
open Catalog

def paragraph10 : List String := ["דיליף", "מכ\"ג", "באלמנה", "מה", "לכ\"ג", "באלמנה", "שכן", "ביאתו", "בעבירה"]
def paragraph11 : List String := ["חלל", "יוכיח", "מה", "לחלל", "שכן", "יצירתו", "בעבירה"]
def paragraph12 : List String := ["כ\"ג", "יוכיח", "וחזר", "הדין"]
def paragraph13 : List String := ["לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שאינו", "ברוב", "קהל", "ובתו", "פסולה", "אף", "כאן", "שאינו", "ברוב", "קהל", "ובתו", "פסולה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev shared (first second : Bool) := first && second
abbrev daughterUnfit (outsideCongregation : Bool) := outsideCongregation

theorem textualCase (s : Bool) :
    ((words.drop 6).take 3 = ["שכן", "ביאתו", "בעבירה"] ∧
     (words.drop 9).take 2 = ["חלל", "יוכיח"]) ∧
    (shared true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 30).take 8 = ["הצד", "השוה", "שבהן", "שאינו", "ברוב", "קהל", "ובתו", "פסולה"]) ∧
    (daughterUnfit a = daughterUnfit b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CommonSideDaughter
