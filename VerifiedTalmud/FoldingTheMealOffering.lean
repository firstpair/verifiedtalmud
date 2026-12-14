import VerifiedTalmud.Catalog
/-! 75b:3–4. “Pieces” excludes breaking into only two, and “it into pieces” excludes crumbs; the model takes the Israelite’s four pieces as the measure and counts pieces. The Israelite’s offering is folded twice, one into two and two into four; the priest’s is folded once, into two but not into four. -/
namespace Talmud.FoldingTheMealOffering
open Catalog

def paragraph3 : List String := ["גמ׳", "תנו", "רבנן", "פתות", "יכול", "לשנים", "תלמוד", "לומר", "פתים", "אי", "פתים", "יכול", "יעשנה", "פירורין", "תלמוד", "לומר", "אותה", "אותה", "לפתיתים", "ולא", "פתיתה", "לפתיתים"]
def paragraph4 : List String := ["הא", "כיצד", "מנחת", "ישראל", "קופל", "אחד", "לשנים", "ושנים", "לארבעה", "ומבדיל", "מנחת", "[כהנים]", "וכהן", "משיח", "היה", "מקפלה", "וכו'", "והא", "אנן", "תנן", "לא", "היה", "מקפלה", "אמר", "רבה", "אינו", "מקפלה", "לארבעה", "אבל", "מקפלה", "לשנים"]

def words : List String := paragraph3 ++ paragraph4
abbrev validBreak (pieces : Nat) : Bool := 2 < pieces && pieces ≤ 4
abbrev afterFolds (k : Nat) : Nat := 2 ^ k
abbrev folds (israelite : Bool) : Nat := if israelite then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 46).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 17).take 5 = ["אותה", "לפתיתים", "ולא", "פתיתה", "לפתיתים"]) ∧
    (validBreak 2 = false ∧ validBreak 4 = true ∧ validBreak 8 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 47).take 6 = ["אינו", "מקפלה", "לארבעה", "אבל", "מקפלה", "לשנים"]) ∧
    (afterFolds (folds true) = 4 ∧ afterFolds (folds false) = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoldingTheMealOffering
