import VerifiedTalmud.Catalog
/-! 48b:1–2. The flag says whether the craftsman acquires the improvement. Craftsman acquiring improvement. -/
namespace Talmud.CraftsmanAcquiresTheImprovement
open Catalog

def paragraph1 : List String := ["אינה", "לשכירות", "אלא", "בסוף", "ומר", "סבר", "ישנה", "לשכירות", "מתחלה", "ועד", "סוף"]
def paragraph2 : List String := ["ואיבעית", "אימא", "דכ\"ע", "ישנה", "לשכירות", "מתחלה", "ועד", "סוף", "ומקדש", "במלוה", "אינה", "מקודשת", "והכא", "באומן", "קונה", "בשבח", "כלי", "קמיפלגי", "מר", "סבר", "אומן", "קונה", "בשבח", "כלי", "ומר", "סבר", "אין", "אומן", "קונה", "בשבח", "כלי"]

def words : List String := paragraph1 ++ paragraph2
abbrev betrothed3289 (acquiresImprovement : Bool) : Bool := acquiresImprovement

theorem textualCase  :
    ((words.drop 0).take 4 = ["אינה", "לשכירות", "אלא", "בסוף"]) ∧
    (betrothed3289 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 13 = ["מר", "סבר", "אומן", "קונה", "בשבח", "כלי", "ומר", "סבר", "אין", "אומן", "קונה", "בשבח", "כלי"]) ∧
    (betrothed3289 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CraftsmanAcquiresTheImprovement
