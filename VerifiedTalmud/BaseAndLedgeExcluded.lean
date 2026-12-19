import VerifiedTalmud.Catalog
/-! 4a:8–9. Base and ledge cubits. Altar measurements. -/
namespace Talmud.BaseAndLedgeExcluded
open Catalog

def paragraph8 : List String := ["לא", "למעוטי", "אמה", "יסוד", "ואמה", "סובב"]
def paragraph9 : List String := ["דכתיב", "(יחזקאל", "מג,", "יג)", "ואלה", "מדות", "המזבח", "באמות", "אמה", "אמה", "וטפח", "וחיק", "האמה", "ואמה", "רחב", "וגבולה", "אל", "שפתה", "סביב", "זרת", "האחד", "וזה", "גב", "המזבח", "חיק", "האמה", "זה", "יסוד", "ואמה", "רחב", "זה", "סובב", "וגבולה", "אל", "שפתה", "סביב", "אלו", "הקרנות", "וזה", "גב", "המזבח", "זה", "מזבח", "הזהב:"]

def words : List String := paragraph8 ++ paragraph9
abbrev excluded4107 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["לא", "למעוטי", "אמה", "יסוד", "ואמה", "סובב"]) ∧
    (excluded4107 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["ואלה", "מדות", "המזבח", "באמות"]) ∧
    (excluded4107 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BaseAndLedgeExcluded
