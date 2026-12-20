import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 49b:5, 49b:8. Draw the two possible routes to the guilt offering. One passes from burnt to sin and then to guilt, and the other goes directly from burnt to guilt. In Ravina’s response to Mar Zutra son of Rav Mari, a direct route works even if chaining is barred. The conclusion about the method depends on the extra juxtaposition beyond this shared outcome. -/
namespace Talmud.AComparisonAfterAComparison
open Catalog

def paragraph5 : List String := ["למה", "לי", "לאקשויי", "לחטאת", "למה", "לי", "לאקשויי", "לעולה"]
def paragraph8 : List String := ["הוה", "אמינא", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בהיקש", "וכי", "תימא", "ניקשי", "אקושי", "לחטאת", "ניחא", "ליה", "דמקיש", "ליה", "לעיקר", "ולא", "נקיש", "ליה", "לטפל", "להכי", "אקשיה", "לחטאת", "ואקשיה", "לעולה", "למימר", "דבר", "הלמד", "בהיקש", "שאינו", "חוזר", "ומלמד", "בהיקש"]
def context49bp6 : List String := ["אמר", "רבינא", "איצטריך", "אי", "אקשיה", "לחטאת", "ולא", "אקשיה", "לעולה", "הוה", "אמינא", "חטאת", "מהיכן", "למדה", "מעולה", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בהיקש"]
def context49bp7 : List String := ["א\"ל", "מר", "זוטרא", "בריה", "דרב", "מרי", "לרבינא", "וניקשיה", "לעולה", "ולא", "ניקשיה", "לחטאת"]
def words : List String := paragraph5 ++ paragraph8

def reaches (first next direct chain : Bool) := direct || (first && next && chain)

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context49bp6.drop 0).take 2 = ["אמר", "רבינא"]) else
  if p = «mar-zutra-b-rav-mari» then decide ((context49bp7.drop 1).take 5 = ["מר", "זוטרא", "בריה", "דרב", "מרי"]) else
  false

theorem directAndIndirect (a b d : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (context49bp6.drop 11).take 4 = ["חטאת", "מהיכן", "למדה", "מעולה"] ∧
     (words.drop 0).take 8 = ["למה", "לי", "לאקשויי", "לחטאת", "למה", "לי", "לאקשויי", "לעולה"]) ∧
    (reaches a b d true ≠ reaches a b d false ↔ a = true ∧ b = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases d <;> decide

theorem directRouteSuffices (a b : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «mar-zutra-b-rav-mari» = true ∧
     (words.drop 21).take 5 = ["ניחא", "ליה", "דמקיש", "ליה", "לעיקר"] ∧
     (words.drop 36).take 7 = ["דבר", "הלמד", "בהיקש", "שאינו", "חוזר", "ומלמד", "בהיקש"]) ∧
    (reaches a b true false = true ∧ reaches a b true false = reaches a b true true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AComparisonAfterAComparison
