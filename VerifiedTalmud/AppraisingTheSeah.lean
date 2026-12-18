import VerifiedTalmud.Catalog
/-! 58b:1–2. No. How the court appraises. -/
namespace Talmud.AppraisingTheSeah
open Catalog

def paragraph1 : List String := ["ולאסטמורי", "בגוה", "תיקו"]
def paragraph2 : List String := ["כיצד", "משלמת", "מה", "שהזיקה", "וכו':", "מנה\"מ"]

def words : List String := paragraph1 ++ paragraph2
abbrev resolved3321 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["ולאסטמורי", "בגוה", "תיקו"]) ∧
    (resolved3321 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 6 = ["כיצד", "משלמת", "מה", "שהזיקה", "וכו':", "מנה\"מ"]) ∧
    (resolved3321 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AppraisingTheSeah
