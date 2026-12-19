import VerifiedTalmud.Catalog
/-! 94a:1–2. Asked. Where announced, or not. -/
namespace Talmud.WhereAnnounced
open Catalog

def paragraph1 : List String := ["חתוכה", "נמי", "לישדר", "ליה", "דהא", "לא", "אתו", "למזבן", "מיניה", "אלא", "במקום", "שמכריזין", "שלימה", "נמי", "לא", "לישדר", "ליה", "דחתיך", "ליה", "ומזבין", "ליה"]
def paragraph2 : List String := ["אי", "בעית", "אימא", "במקום", "שמכריזין", "ואי", "בעית", "אימא", "במקום", "שאין", "מכריזין"]

def words : List String := paragraph1 ++ paragraph2
abbrev both3958 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["חתוכה", "נמי", "לישדר", "ליה"]) ∧
    (both3958 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 5 = ["אי", "בעית", "אימא", "במקום", "שמכריזין"]) ∧
    (both3958 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhereAnnounced
