import VerifiedTalmud.Catalog
/-! 76a:4–5. Taught. By analogy. -/
namespace Talmud.TwelveLoaves
open Catalog

def paragraph4 : List String := ["כל", "המנחות", "באות", "כו'", "שתים", "עשרה:", "לחם", "הפנים", "בהדיא", "כתיב", "ביה"]
def paragraph5 : List String := ["חביתי", "כהן", "גדול", "אתיא", "חוקה", "חוקה", "מלחם", "הפנים"]

def words : List String := paragraph4 ++ paragraph5
abbrev loaves4270 : Nat := 12

theorem textualCase  :
    ((words.drop 0).take 6 = ["כל", "המנחות", "באות", "כו'", "שתים", "עשרה:"]) ∧
    (loaves4270 = 12) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 8 = ["חביתי", "כהן", "גדול", "אתיא", "חוקה", "חוקה", "מלחם", "הפנים"]) ∧
    (loaves4270 = 12) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwelveLoaves
