import VerifiedTalmud.Catalog
/-! 52a:1–2. Acquired. Go take possession. -/
namespace Talmud.HandingOverTheKey
open Catalog

def paragraph1 : List String := ["כיון", "שמסר", "לו", "מפתח", "קנה"]
def paragraph2 : List String := ["ה\"ד", "אי", "בכספא", "ליקני", "בכספא", "אי", "בחזקה", "ליקני", "בחזקה", "לעולם", "בחזקה", "ובעי", "למימר", "ליה", "לך", "חזק", "וקני", "וכיון", "שמסר", "לו", "מפתח", "כמאן", "דאמר", "ליה", "לך", "חזק", "וקני", "דמי"]

def words : List String := paragraph1 ++ paragraph2
abbrev acquired3930 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["כיון", "שמסר", "לו", "מפתח", "קנה"]) ∧
    (acquired3930 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 7 = ["כמאן", "דאמר", "ליה", "לך", "חזק", "וקני", "דמי"]) ∧
    (acquired3930 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandingOverTheKey
