import VerifiedTalmud.Catalog
/-! 10b:11–13. Measure in perutot. Reconstruct the starting amount from the stated intermediate forty-eight and an exact sixteenfold ratio. The question compares the cited one peruta with the computed three. Require division without remainder and leave the objection unresolved. -/
namespace Talmud.FortyEightPerutotAndTheObjection
open Catalog

def paragraph11 : List String := ["ומדחס", "רחמנא", "עליה", "דדלות", "למיהוי", "חד", "משית", "עשר", "בעשירות", "חס", "רחמנא", "עליה", "דדלי", "דלות", "למיהוי", "חד", "משית", "עשר", "בדלות"]
def paragraph12 : List String := ["א\"כ", "דלות", "כמה", "הויא", "ריבעא", "וכמה", "פריטי", "בריבעא", "ארבעים", "ותמניא", "פריטי", "חד", "משית", "עשר", "כמה", "הוי", "דדלות", "תלתא", "פריטי"]
def paragraph13 : List String := ["דקתני", "מכאן", "אתה", "למד", "לעשירית", "האיפה", "בפרוטה", "אמאי", "פרוטה", "האמרת", "עשירית", "האיפה", "דלי", "דלות", "הוא", "ואמרת", "חד", "משית", "סרי", "דדלות", "הוא", "דחשבינן", "דג'", "פריטי", "הויין"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev reduced (value : Nat) := value / 16

theorem textualCase  :
    ((words.drop 5).take 4 = ["חד", "משית", "עשר", "בעשירות"] ∧
     (words.drop 15).take 4 = ["חד", "משית", "עשר", "בדלות"] ∧
     (words.drop 27).take 3 = ["ארבעים", "ותמניא", "פריטי"] ∧
     (words.drop 36).take 2 = ["תלתא", "פריטי"]) ∧
    (reduced (16*48) = 48 ∧ reduced 48 = 3 ∧ 16 * reduced 48 = 48) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 42).take 5 = ["לעשירית", "האיפה", "בפרוטה", "אמאי", "פרוטה"] ∧
     (words.drop 59).take 4 = ["דחשבינן", "דג'", "פריטי", "הויין"]) ∧
    ((reduced n = 1 ∧ n % 16 = 0) ↔ n = 16) := by
  refine ⟨by decide, ?_⟩
  unfold reduced; omega

end Talmud.FortyEightPerutotAndTheObjection
