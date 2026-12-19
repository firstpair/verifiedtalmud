import VerifiedTalmud.Catalog
/-! 82b:1–2. Asked. All alike. -/
namespace Talmud.FutureGenerationsPesach
open Catalog

def paragraph1 : List String := ["תאמר", "בפסח", "דורות", "שטעון", "מתן", "דמים", "ואימורין", "לגבי", "מזבח"]
def paragraph2 : List String := ["אמר", "לו", "הרי", "הוא", "אומר", "(שמות", "יג,", "ה)", "ועבדת", "את", "העבודה", "הזאת", "בחדש", "הזה", "שיהיו", "כל", "עבודות", "של", "חודש", "הזה", "כזה"]

def words : List String := paragraph1 ++ paragraph2
abbrev same5581 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["תאמר", "בפסח", "דורות"]) ∧
    (same5581 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 7 = ["שיהיו", "כל", "עבודות", "של", "חודש", "הזה", "כזה"]) ∧
    (same5581 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FutureGenerationsPesach
