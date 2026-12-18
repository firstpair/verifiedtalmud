import VerifiedTalmud.Catalog
/-! 58b:1–2. The flag says whether money was taken from him by law. Blood heads illness, wine heads cures. -/
namespace Talmud.JudgeWhoLostInCourt
open Catalog

def paragraph1 : List String := ["ומזמין", "(להו)", "לדינא", "פסליה", "אלא", "כל", "דיין", "דמתקרי", "לדין", "ומפקין", "מיניה", "ממונא", "בדין", "לאו", "שמיה", "דיין", "כתבו", "הכי", "ברם", "סאבי", "דיהודאי", "אמרי", "כל", "דיין", "דמתקרי", "לדין", "ומפקין", "מיניה", "ממונא", "בדין", "לאו", "שמיה", "דיין"]
def paragraph2 : List String := ["חזא", "דכתיב", "בראש", "כל", "מותא", "אנא", "דם", "בראש", "כל", "חיין", "אנא", "חמר", "אלא", "מעתה", "דנפיל", "מאיגרא", "ומית", "ודנפיל", "מדיקלא", "ומית", "דמא", "קטליה", "ותו", "מן", "דדרכיה", "למימת", "משקו", "ליה", "חמרא", "וחיי", "אלא", "הכי", "בעי", "למכתב", "בראש", "כל", "מרעין", "אנא", "דם", "בראש", "כל", "אסוון", "אנא", "חמר", "כתבו", "הכי", "ברם", "סאבי", "דיהודאי", "אמרי", "בראש", "כל", "מרעין", "אנא", "דם", "בראש", "כל", "אסוון", "אנא", "חמר", "באתר", "דלית", "חמר", "תמן", "מתבעו", "סמנין"]

def words : List String := paragraph1 ++ paragraph2
abbrev judge3236 (lost : Bool) : Bool := !lost

theorem textualCase  :
    ((words.drop 4).take 12 = ["אלא", "כל", "דיין", "דמתקרי", "לדין", "ומפקין", "מיניה", "ממונא", "בדין", "לאו", "שמיה", "דיין"]) ∧
    (judge3236 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 67).take 10 = ["בראש", "כל", "מרעין", "אנא", "דם", "בראש", "כל", "אסוון", "אנא", "חמר"]) ∧
    (judge3236 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgeWhoLostInCourt
