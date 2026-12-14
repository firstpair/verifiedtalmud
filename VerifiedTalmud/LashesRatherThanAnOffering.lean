import VerifiedTalmud.Catalog
/-! 37a:1–3. The flags mark an intentional oath and a warning by witnesses. Lashes imply a warning, and the baraita mentions lashes and no offering. A person prefers bringing an offering to being flogged; severity is ranked 2 for lashes and 1 for an offering alone. -/
namespace Talmud.LashesRatherThanAnOffering
open Catalog

def paragraph1 : List String := ["להו", "הזיד", "בשבועת", "הפקדון", "והתרו", "בו", "מהו", "כיון", "דחידוש", "הוא", "דבכל", "התורה", "לא", "אשכחן", "מזיד", "דמייתי", "קרבן", "והכא", "מייתי", "קרבן", "לא", "שנא", "אתרו", "ביה", "ולא", "שנא", "לא", "אתרו", "ביה", "או", "דלמא", "ה\"מ", "היכא", "דלא", "אתרו", "ביה", "אבל", "היכא", "דאתרו", "ביה", "מילקא", "לקי", "קרבן", "לא", "מייתי", "או", "דלמא", "הא", "והא", "עבדינא"]
def paragraph2 : List String := ["א\"ל", "תנינא", "חמורה", "הימנה", "שבועת", "הפקדון", "שחייבין", "על", "זדונה", "מכות", "ועל", "שגגתה", "אשם", "בכסף", "שקלים", "מדקאמר", "ליה", "על", "זדונה", "מכות", "מכלל", "דאתרו", "ביה", "וקאמר", "מכות", "אין", "קרבן", "לא"]
def paragraph3 : List String := ["ומאי", "חומרא", "דניחא", "ליה", "לאיניש", "דמייתי", "קרבן", "ולא", "לילקי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev bringsOffering (intentional warned : Bool) := !intentional || !warned
def severity (lashed offering : Bool) : Nat := if lashed then 2 else if offering then 1 else 0

theorem textualCase  :
    ((words.drop 74).take 4 = ["מכות", "אין", "קרבן", "לא"]) ∧
    (bringsOffering true true = false ∧ bringsOffering true false = true ∧ bringsOffering false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 80).take 7 = ["דניחא", "ליה", "לאיניש", "דמייתי", "קרבן", "ולא", "לילקי"]) ∧
    (severity true false > severity false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LashesRatherThanAnOffering
