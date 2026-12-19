import VerifiedTalmud.Catalog
/-! 89b:4–5. Raised. Do not mix fats. -/
namespace Talmud.FatsNotMixed
open Catalog

def paragraph4 : List String := ["גמ׳", "ורמינהו"]
def paragraph5 : List String := ["(ויקרא", "ג,", "ה)", "והקטירו", "שלא", "יערב", "חלבים", "בחלבים"]

def words : List String := paragraph4 ++ paragraph5
abbrev mix3548 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["גמ׳", "ורמינהו"]) ∧
    (mix3548 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["והקטירו", "שלא", "יערב", "חלבים", "בחלבים"]) ∧
    (mix3548 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatsNotMixed
