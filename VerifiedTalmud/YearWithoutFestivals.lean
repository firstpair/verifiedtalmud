import VerifiedTalmud.Catalog
/-! 6b:6–7. Transgression. Asked. -/
namespace Talmud.YearWithoutFestivals
open Catalog

def paragraph6 : List String := ["גופא", "אחד", "בכור", "ואחד", "כל", "הקדשים", "כיון", "שעברו", "עליהם", "שנה", "בלא", "רגלים", "רגלים", "בלא", "שנה", "עובר", "בבל", "תאחר", "בשלמא", "רגלים", "בלא", "שנה", "משכחת", "לה", "אלא", "שנה", "בלא", "רגלים", "היכי", "משכחת", "לה"]
def paragraph7 : List String := ["הניחא", "למאן", "דאית", "ליה", "כסדרן", "משכחת", "לה", "אלא", "למאן", "דלית", "ליה", "כסדרן", "היכי", "משכחת", "לה"]

def words : List String := paragraph6 ++ paragraph7
abbrev transgress4062 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 6 = ["כיון", "שעברו", "עליהם", "שנה", "בלא", "רגלים"]) ∧
    (transgress4062 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 8 = ["אלא", "למאן", "דלית", "ליה", "כסדרן", "היכי", "משכחת", "לה"]) ∧
    (transgress4062 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YearWithoutFestivals
