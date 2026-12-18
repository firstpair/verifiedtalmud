import VerifiedTalmud.Catalog
/-! 35a:1–5. The flags say whether the forbidden substance is present and whether it acts on the food. The rennet curdles it, so it counts as present. -/
namespace Talmud.RennetThatCurdles
open Catalog

def paragraph1 : List String := ["מכלל", "דאיסורי", "הנאה", "שרו", "פרשייהו"]
def paragraph2 : List String := ["ומדקא\"ל", "מפני", "שמעמידין", "אותה", "בקיבת", "עגלי", "עבודת", "כוכבים", "וקא", "מהדר", "ליה", "א\"כ", "למה", "לא", "אסרוה", "בהנאה", "מכלל", "דעבודת", "כוכבים", "אסור", "פרשייהו"]
def paragraph3 : List String := ["ולהדר", "ליה", "משום", "דליתיה", "לאיסורא", "בעיניה"]
def paragraph4 : List String := ["דהא", "מורייס", "לרבנן", "דלא", "אסרוהו", "בהנאה", "מ\"ט", "לאו", "משום", "דליתיה", "לאיסורא", "בעיניה"]
def paragraph5 : List String := ["אמרי", "הכא", "כיון", "דאוקמיה", "קא", "מוקים", "חשיב", "ליה", "כמאן", "דאיתיה", "לאיסוריה", "בעיניה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev forbidden2254 (present curdles : Bool) := present || curdles

theorem textualCase  :
    ((words.drop 32).take 6 = ["דהא", "מורייס", "לרבנן", "דלא", "אסרוהו", "בהנאה"]) ∧
    (forbidden2254 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 46).take 10 = ["כיון", "דאוקמיה", "קא", "מוקים", "חשיב", "ליה", "כמאן", "דאיתיה", "לאיסוריה", "בעיניה:"]) ∧
    (forbidden2254 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RennetThatCurdles
