import VerifiedTalmud.Catalog
/-! 99b:4–5. Liable. Perhaps. -/
namespace Talmud.NeedleRaised
open Catalog

def paragraph4 : List String := ["א\"ל", "ואת", "לא", "תסברא", "והתנן", "הנוטל", "מהן", "ונותן", "על", "גבן", "חייב", "א\"ל", "דילמא", "מתני'", "במחט"]
def paragraph5 : List String := ["מחט", "נמי", "א\"א", "דלא", "מדליא", "פורתא", "דאית", "ליה", "מורשא", "א\"נ", "דרמיא", "בחריצה"]

def words : List String := paragraph4 ++ paragraph5
abbrev liable4468 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 6 = ["הנוטל", "מהן", "ונותן", "על", "גבן", "חייב"]) ∧
    (liable4468 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 3 = ["דילמא", "מתני'", "במחט"]) ∧
    (liable4468 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeedleRaised
