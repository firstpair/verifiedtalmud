import VerifiedTalmud.Catalog
/-! 98a:1. Yes. Entirely intact. -/
namespace Talmud.AllHerVirginity
open Catalog

def words : List String := ["בבתוליה", "שיהו", "כל", "בתוליה", "קיימין", "בין", "בכדרכה", "בין", "שלא", "כדרכה"]

abbrev intact3991 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["בבתוליה"]) ∧
    (intact3991 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["שיהו", "כל", "בתוליה", "קיימין"]) ∧
    (intact3991 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AllHerVirginity
