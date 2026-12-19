import VerifiedTalmud.Catalog
/-! 43b:4–5. Bone. Asked. -/
namespace Talmud.BoneBarleySizeSought
open Catalog

def paragraph4 : List String := ["מיתיבי", "(ויקרא", "כא,", "ג)", "לה", "יטמא", "לה", "הוא", "מטמא", "ואינו", "מטמא", "לאיבריה", "לפי", "שאינו", "מטמא", "לאבר", "מן", "החי", "של", "אביו", "אבל", "מחזיר", "הוא", "על", "עצם", "כשעורה"]
def paragraph5 : List String := ["מאי", "מחזיר", "הוא", "על", "עצם", "כשעורה", "לאו", "למימרא", "דאי", "מיחסר", "פורתא"]

def words : List String := paragraph4 ++ paragraph5
abbrev seeks5622 : Bool := true

theorem textualCase  :
    ((words.drop 20).take 6 = ["אבל", "מחזיר", "הוא", "על", "עצם", "כשעורה"]) ∧
    (seeks5622 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 6 = ["מאי", "מחזיר", "הוא", "על", "עצם", "כשעורה"]) ∧
    (seeks5622 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoneBarleySizeSought
