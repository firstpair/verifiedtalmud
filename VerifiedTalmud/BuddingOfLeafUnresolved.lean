import VerifiedTalmud.Catalog
/-! 69a:1–3. Asked. Unresolved. -/
namespace Talmud.BuddingOfLeafUnresolved
open Catalog

def paragraph1 : List String := ["בכורים", "לפירא", "קא", "אמרינן", "למזבח", "קא", "אמרינן", "והא", "אכיל", "לה", "מזבח", "מפירי", "דהא", "שתא"]
def paragraph2 : List String := ["בעי", "רמי", "בר", "חמא", "שתי", "הלחם", "הנצה", "שריא", "או", "חנטה", "שרייה", "מאי", "הנצה", "ומאי", "חנטה", "אילימא", "הנצה", "דפירא", "וחנטה", "דפירא", "השתא", "השרשה", "שריא", "הנצה", "וחנטה", "מיבעיא"]
def paragraph3 : List String := ["אלא", "הנצה", "דעלה", "וחנטה", "דעלה", "מי", "הוי", "כי", "השרשה", "או", "לא", "תיקו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev resolved5205 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 14).take 4 = ["בעי", "רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 18).take 7 = ["שתי", "הלחם", "הנצה", "שריא", "או", "חנטה", "שרייה"]) ∧
    (resolved5205 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 45).take 7 = ["מי", "הוי", "כי", "השרשה", "או", "לא", "תיקו"]) ∧
    (resolved5205 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BuddingOfLeafUnresolved
