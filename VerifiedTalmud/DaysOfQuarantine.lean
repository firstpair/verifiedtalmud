import VerifiedTalmud.Catalog
/-! 56b:1–2. Not counted. Not counted either. -/
namespace Talmud.DaysOfQuarantine
open Catalog

def paragraph1 : List String := ["מה", "ימי", "חלוטו", "טעון", "תגלחת", "אף", "ימי", "ספרו", "ומה", "ימי", "חלוטו", "אין", "עולין", "לו", "מן", "המנין", "אף", "ימי", "ספרו"]
def paragraph2 : List String := ["יכול", "אף", "ימי", "הסגרו", "כן", "והדין", "נותן", "חלוט", "מטמא", "משכב", "ומושב", "וימי", "הסגרו", "מטמא", "משכב", "ומושב", "אם", "למדת", "לימי", "חלוטו", "שאין", "עולין", "לו", "מן", "המנין", "אף", "ימי", "הסגרו", "אין", "עולין", "לו", "מן", "המנין"]

def words : List String := paragraph1 ++ paragraph2
abbrev counted3828 : Bool := false

theorem textualCase  :
    ((words.drop 8).take 8 = ["ומה", "ימי", "חלוטו", "אין", "עולין", "לו", "מן", "המנין"]) ∧
    (counted3828 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 44).take 8 = ["אף", "ימי", "הסגרו", "אין", "עולין", "לו", "מן", "המנין"]) ∧
    (counted3828 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DaysOfQuarantine
