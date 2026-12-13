import VerifiedTalmud.Catalog
/-! 23b:6–7. Of the two quoted warrants, Hezekiah’s contains two words and Abahu’s a single word. The word counts distinguish their derivations. The mention of common prohibition follows both derivations and precedes the proposed case of ordinary animals in the courtyard. -/
namespace Talmud.HezekiahAndAbahuOnDifferentDerivations
open Catalog

def paragraph6 : List String := ["מכדי", "אותבינהו", "כל", "הני", "קראי", "ושנינהו", "חזקיה", "ורבי", "אבהו", "במאי", "פליגי", "בחמץ", "בפסח", "ואליבא", "דרבנן", "בשור", "הנסקל", "ואליבא", "דדברי", "הכל", "חזקיה", "נפיק", "ליה", "מלא", "יאכל", "ורבי", "אבהו", "נפיק", "ליה", "מנבילה"]
def paragraph7 : List String := ["מכדי", "בין", "למר", "ובין", "למר", "אסורין", "בהנאה", "מאי", "בינייהו", "איכא", "בינייהו", "חולין", "שנשחטו", "בעזרה", "חזקיה", "סבר", "לא", "יאכל", "למעוטי", "הני", "אותו", "למעוטי", "חולין", "שנשחטו", "בעזרה"]

def words : List String := paragraph6 ++ paragraph7
def citation (first : Bool) := if first then (words.drop 23).take 2 else (words.drop 29).take 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 8).take 1 = ["אבהו"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 20).take 5 = ["חזקיה", "נפיק", "ליה", "מלא", "יאכל"] ∧
     (words.drop 25).take 5 = ["ורבי", "אבהו", "נפיק", "ליה", "מנבילה"]) ∧
    ((citation p).length = 2 ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 31).take 6 = ["בין", "למר", "ובין", "למר", "אסורין", "בהנאה"] ∧
     (words.drop 39).take 5 = ["איכא", "בינייהו", "חולין", "שנשחטו", "בעזרה"]) ∧
    (23 < 29 ∧ 29 < 35 ∧ 35 < 39) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HezekiahAndAbahuOnDifferentDerivations
