import VerifiedTalmud.Catalog
/-! 4b:1–2. The flags say whether he mourns and whether the marriage was consummated. The Gemara asks. -/
namespace Talmud.MournerAndMenstruant
open Catalog

def paragraph1 : List String := ["הכי", "קאמר", "וכן", "מי", "שפירסה", "אשתו", "נדה", "ולא", "בעל", "הוא", "ישן", "בין", "האנשים", "ואשתו", "ישנה", "בין", "הנשים"]
def paragraph2 : List String := ["למימרא", "דאבילות", "קילא", "ליה", "מנדה"]

def words : List String := paragraph1 ++ paragraph2
abbrev sleepsApart3250 (mourner consummated : Bool) : Bool := mourner || !consummated

theorem textualCase  :
    ((words.drop 2).take 11 = ["וכן", "מי", "שפירסה", "אשתו", "נדה", "ולא", "בעל", "הוא", "ישן", "בין", "האנשים"]) ∧
    (sleepsApart3250 false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 5 = ["למימרא", "דאבילות", "קילא", "ליה", "מנדה"]) ∧
    (sleepsApart3250 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MournerAndMenstruant
