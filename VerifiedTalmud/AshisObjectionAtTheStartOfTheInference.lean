import VerifiedTalmud.Catalog
/-! 4b:5–7. The yevama lacks the document route used in the target case. Test only this suggested distinction. For Rav Ashi’s objection require parity on release by money. The Hebrew maidservant and the target differ on that feature. -/
namespace Talmud.AshisObjectionAtTheStartOfTheInference
open Catalog

def paragraph5 : List String := ["יבמה", "תוכיח", "שנקנית", "בביאה", "ואינה", "נקנית", "בכסף", "מה", "ליבמה", "שכן", "אין", "נקנית", "בשטר", "תאמר", "בזו", "שנקנית", "בשטר"]
def paragraph6 : List String := ["ת\"ל", "כי", "יקח", "איש", "הא", "למה", "לי", "קרא", "הא", "אתיא", "לה", "אמר", "רב", "אשי", "משום", "דאיכא", "למימר", "מעיקרא", "דדינא", "פירכא"]
def paragraph7 : List String := ["מהיכא", "קא", "מייתית", "לה", "מאמה", "העבריה", "מה", "לאמה", "העבריה", "שכן", "יוצאה", "בכסף", "תאמר", "בזו", "שאינה", "יוצאה", "בכסף", "ת\"ל", "כי", "יקח", "איש"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev comparable (source target : Bool) := source == target
abbrev transfer (documentReply sourceExit targetExit : Bool) := documentReply && comparable sourceExit targetExit

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 29).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 7 = ["יבמה", "תוכיח", "שנקנית", "בביאה", "ואינה", "נקנית", "בכסף"] ∧
     (words.drop 9).take 8 = ["שכן", "אין", "נקנית", "בשטר", "תאמר", "בזו", "שנקנית", "בשטר"]) ∧
    (comparable false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 28).take 9 = ["אמר", "רב", "אשי", "משום", "דאיכא", "למימר", "מעיקרא", "דדינא", "פירכא"] ∧
     (words.drop 46).take 8 = ["שכן", "יוצאה", "בכסף", "תאמר", "בזו", "שאינה", "יוצאה", "בכסף"]) ∧
    (transfer d true false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AshisObjectionAtTheStartOfTheInference
