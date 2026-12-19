import VerifiedTalmud.Catalog
/-! 58a:1–2. Pots around. Only sandals beneath. -/
namespace Talmud.ScholarsBed
open Catalog

def paragraph1 : List String := ["למדורה", "וקדרות", "מקיפות", "אותה"]
def paragraph2 : List String := ["מטה", "של", "תלמידי", "חכמים", "כיצד", "כל", "שאין", "תחתיה", "אלא", "סנדלין", "בימות", "החמה", "ומנעלין", "בימות", "הגשמים", "ושל", "עם", "הארץ", "דומה", "לאוצר", "בלוס:"]

def words : List String := paragraph1 ++ paragraph2
abbrev underBed3982 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["למדורה", "וקדרות", "מקיפות", "אותה"]) ∧
    (underBed3982 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["מטה", "של", "תלמידי", "חכמים", "כיצד"]) ∧
    (underBed3982 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScholarsBed
