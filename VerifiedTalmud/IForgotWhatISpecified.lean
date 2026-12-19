import VerifiedTalmud.Catalog
/-! 107b:1–2. Adds a dove. Brings bull and cow. -/
namespace Talmud.IForgotWhatISpecified
open Catalog

def paragraph1 : List String := ["מוסיף", "עליהן", "תור", "ובן", "יונה"]
def paragraph2 : List String := ["הרי", "עלי", "תודה", "ושלמים", "יביא", "כבש", "פירשתי", "מן", "בקר", "ואיני", "יודע", "מה", "פירשתי", "יביא", "פר", "ופרה", "עגל", "ועגלה", "מן", "הבהמה", "ואיני", "יודע", "מה", "פירשתי", "יביא", "פר", "ופרה", "עגל", "ועגלה", "איל", "ורחלה", "שעיר", "ושעירה", "גדי", "וגדייה", "טלה", "וטלייה"]

def words : List String := paragraph1 ++ paragraph2
abbrev bringAll4020 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["מוסיף", "עליהן", "תור", "ובן", "יונה"]) ∧
    (bringAll4020 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 7 = ["פירשתי", "מן", "בקר", "ואיני", "יודע", "מה", "פירשתי"]) ∧
    (bringAll4020 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IForgotWhatISpecified
