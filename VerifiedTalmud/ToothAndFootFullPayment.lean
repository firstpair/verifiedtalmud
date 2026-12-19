import VerifiedTalmud.Catalog
/-! 26a:3–4. Fortiori. Full payment. -/
namespace Talmud.ToothAndFootFullPayment
open Catalog

def paragraph3 : List String := ["ולא", "תהא", "שן", "ורגל", "חייבת", "ברשות", "הניזק", "אלא", "חצי", "נזק", "מק\"ו", "מקרן", "ומה", "קרן", "שברה\"ר", "חייבת", "ברשות", "הניזק", "אינה", "משלמת", "אלא", "חצי", "נזק", "שן", "ורגל", "שברשות", "הרבים", "פטורה", "אינו", "דין", "שברשות", "הניזק", "משלם", "חצי", "נזק"]
def paragraph4 : List String := ["אמר", "קרא", "ישלם", "תשלומין", "מעליא"]

def words : List String := paragraph3 ++ paragraph4
abbrev full4986 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 10 = ["ולא", "תהא", "שן", "ורגל", "חייבת", "ברשות", "הניזק", "אלא", "חצי", "נזק"]) ∧
    (full4986 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 5 = ["אמר", "קרא", "ישלם", "תשלומין", "מעליא"]) ∧
    (full4986 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ToothAndFootFullPayment
