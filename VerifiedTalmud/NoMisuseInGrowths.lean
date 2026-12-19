import VerifiedTalmud.Catalog
/-! 26b:5–6. Tree. No misuse. -/
namespace Talmud.NoMisuseInGrowths
open Catalog

def paragraph5 : List String := ["אלא", "מאי", "בתר", "אילן", "אזלינן", "אימא", "סיפא", "של", "הקדש", "הבאים", "בשל", "הדיוט", "לא", "נהנין", "ולא", "מועלין", "ואי", "בתר", "אילן", "אזלינן", "אמאי", "לא", "מועלין"]
def paragraph6 : List String := ["מידי", "איריא", "בגידולין", "הבאין", "לאחר", "מכאן", "עסקינן", "וקא", "סבר", "אין", "מעילה", "בגידולין"]

def words : List String := paragraph5 ++ paragraph6
abbrev misuse5545 : Bool := false

theorem textualCase  :
    ((words.drop 2).take 3 = ["בתר", "אילן", "אזלינן"]) ∧
    (misuse5545 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 5 = ["וקא", "סבר", "אין", "מעילה", "בגידולין"]) ∧
    (misuse5545 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoMisuseInGrowths
