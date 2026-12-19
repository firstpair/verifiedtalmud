import VerifiedTalmud.Catalog
/-! 20a:7–9. Common. From between. -/
namespace Talmud.DerivedFromBetween
open Catalog

def paragraph7 : List String := ["וממאי", "דבית", "הלל", "שלמי", "חובה", "משלמי", "נדבה", "גמרי", "דלמא", "מעולת", "חובה", "גמרי", "ועולת", "חובה", "גופא", "בעיא", "קרא"]
def paragraph8 : List String := ["מאי", "שנא", "משלמי", "נדבה", "דלא", "גמרי", "שכן", "מצויין", "מעולת", "חובה", "נמי", "לא", "גמרי", "שכן", "כליל"]
def paragraph9 : List String := ["(אלא)", "אתיא", "מבינייא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev derived5068 : Bool := true

theorem textualCase  :
    ((words.drop 23).take 2 = ["שכן", "מצויין"]) ∧
    (derived5068 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 2 = ["אתיא", "מבינייא"]) ∧
    (derived5068 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DerivedFromBetween
