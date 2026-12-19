import VerifiedTalmud.Catalog
/-! 55a:4–5. Pays value. Atones. -/
namespace Talmud.StolenBeamRemedy
open Catalog

def paragraph4 : List String := ["ועל", "המריש", "הגזול", "שבנאו", "בבירה", "שיטול", "את", "דמיו", "מפני", "תקנת", "השבים"]
def paragraph5 : List String := ["ועל", "חטאת", "הגזולה", "שלא", "נודעה", "לרבים", "שהיא", "מכפרת", "מפני", "תיקון", "המזבח:"]

def words : List String := paragraph4 ++ paragraph5
abbrev money4314 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 6 = ["שיטול", "את", "דמיו", "מפני", "תקנת", "השבים"]) ∧
    (money4314 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 8 = ["ועל", "חטאת", "הגזולה", "שלא", "נודעה", "לרבים", "שהיא", "מכפרת"]) ∧
    (money4314 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StolenBeamRemedy
