import VerifiedTalmud.Catalog
/-! 30a:14–15. Seems. Should have informed. -/
namespace Talmud.ShouldHaveInformed
open Catalog

def paragraph14 : List String := ["פשיטא"]
def paragraph15 : List String := ["מהו", "דתימא", "התם", "הוא", "דלא", "הוי", "ידע", "ליה", "דלודעיה", "אבל", "הכא", "דידע", "ליה", "הוה", "ליה", "לאודועיה", "קמ\"ל"]

def words : List String := paragraph14 ++ paragraph15
abbrev inform4610 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["פשיטא"]) ∧
    (inform4610 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["הוה", "ליה", "לאודועיה", "קמ\"ל"]) ∧
    (inform4610 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShouldHaveInformed
