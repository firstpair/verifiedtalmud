import VerifiedTalmud.Catalog
/-! 21b:1. The flag says whether it concerns the past. “I ate, I did not eat.” -/
namespace Talmud.VainOathExcludes
open Catalog

def words : List String := ["אימא", "סיפא", "זו", "היא", "שבועת", "שוא", "שחייבין", "על", "זדונה", "מכות", "ועל", "שגגתה", "פטור", "זו", "היא", "למעוטי", "מאי", "מאי", "לאו", "למעוטי", "אכלתי", "ולא", "אכלתי", "דלא", "לקי"]

abbrev lashes3214 (past : Bool) : Bool := !past

theorem textualCase  :
    ((words.drop 2).take 8 = ["זו", "היא", "שבועת", "שוא", "שחייבין", "על", "זדונה", "מכות"]) ∧
    (lashes3214 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 8 = ["מאי", "לאו", "למעוטי", "אכלתי", "ולא", "אכלתי", "דלא", "לקי"]) ∧
    (lashes3214 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VainOathExcludes
