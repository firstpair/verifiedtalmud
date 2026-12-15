import VerifiedTalmud.Catalog
/-! 70b:7–9. Evaluate each report separately. Count witnesses first and distinct signs established by that group second. Increasing the size of the group cures only the numerical witness defect. -/
namespace Talmud.HalfAMatterAndHalfATestimony
open Catalog

def paragraph7 : List String := ["ורבנן", "האי", "דבר", "ולא", "חצי", "דבר", "למעוטי", "מאי", "למעוטי", "אחד", "אומר", "אחד", "בגבה", "ואחד", "אומר", "אחד", "בכריסה"]
def paragraph8 : List String := ["האי", "חצי", "דבר", "וחצי", "עדות", "הוא"]
def paragraph9 : List String := ["אלא", "למעוטי", "שנים", "אומרים", "אחד", "בגבה", "ושנים", "אומרים", "אחד", "בכריסה", "הני", "אמרי", "קטנה", "היא", "והני", "אמרי", "קטנה", "היא:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev defects (witnesses signs : Nat) := (decide (witnesses < 2),decide (signs < 2))

theorem textualCase  :
    ((words.drop 9).take 8 = ["אחד", "אומר", "אחד", "בגבה", "ואחד", "אומר", "אחד", "בכריסה"] ∧
     (words.drop 17).take 6 = ["האי", "חצי", "דבר", "וחצי", "עדות", "הוא"]) ∧
    (defects 1 1 = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 23).take 10 = ["אלא", "למעוטי", "שנים", "אומרים", "אחד", "בגבה", "ושנים", "אומרים", "אחד", "בכריסה"] ∧
     (words.drop 33).take 8 = ["הני", "אמרי", "קטנה", "היא", "והני", "אמרי", "קטנה", "היא:"]) ∧
    (defects n 1 = (false,true) ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [defects]

end Talmud.HalfAMatterAndHalfATestimony
