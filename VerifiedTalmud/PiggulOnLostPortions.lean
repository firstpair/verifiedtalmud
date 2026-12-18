import VerifiedTalmud.Catalog
/-! 7a:1–2. The flag says whether the portions are present. Still it applies. -/
namespace Talmud.PiggulOnLostPortions
open Catalog

def paragraph1 : List String := ["מחשבין", "על", "האבוד", "ועל", "השרוף"]
def paragraph2 : List String := ["והא", "אבוד", "ושרוף", "לא", "איתינון", "בעולם", "ואפ\"ה", "קתני", "מחשבין"]

def words : List String := paragraph1 ++ paragraph2
abbrev piggul2680 (present : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["מחשבין", "על", "האבוד", "ועל", "השרוף"]) ∧
    (piggul2680 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 9 = ["והא", "אבוד", "ושרוף", "לא", "איתינון", "בעולם", "ואפ\"ה", "קתני", "מחשבין"]) ∧
    (piggul2680 false = piggul2680 true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiggulOnLostPortions
