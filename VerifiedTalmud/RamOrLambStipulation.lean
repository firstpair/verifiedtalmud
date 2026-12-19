import VerifiedTalmud.Catalog
/-! 23b:1–2. Brings. No. -/
namespace Talmud.RamOrLambStipulation
open Catalog

def paragraph1 : List String := ["דאמר", "מייתי", "ומתני"]
def paragraph2 : List String := ["מי", "אמרינן", "איל", "וכבש", "מתנה", "בבריה", "לא", "מתנה", "או", "דלמא", "בבריה", "נמי", "מתנה", "דאמר", "אי", "בריה", "הוה", "ליהוי", "כוליה", "נדבה", "תיקו"]

def words : List String := paragraph1 ++ paragraph2
abbrev resolved5512 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["דאמר", "מייתי", "ומתני"]) ∧
    (resolved5512 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 4 = ["ליהוי", "כוליה", "נדבה", "תיקו"]) ∧
    (resolved5512 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RamOrLambStipulation
