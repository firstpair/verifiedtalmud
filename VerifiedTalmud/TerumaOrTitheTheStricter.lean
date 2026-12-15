import VerifiedTalmud.Catalog
/-! 74b:8–9. Teruma has the stringencies of the acronym מחפ״ז, four letters; the numbers are the stringencies counted for teruma and for second tithe. Second tithe has the stringencies of הד״ס ט״ב, five letters, so counted against teruma’s four it is the stricter. -/
namespace Talmud.TerumaOrTitheTheStricter
open Catalog

def paragraph8 : List String := ["ואיפוך", "אנא", "מסתברא", "תרומה", "עדיפא", "שכן", "מחפ\"ז"]
def paragraph9 : List String := ["אדרבה", "מעשר", "עדיפא", "שכן", "הד\"ס", "ט\"ב"]

def words : List String := paragraph8 ++ paragraph9
abbrev moreStringent (terumaPoints tithePoints : Nat) : Bool := decide (terumaPoints ≥ tithePoints)

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואיפוך", "אנא", "מסתברא", "תרומה", "עדיפא"]) ∧
    (moreStringent 4 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["אדרבה", "מעשר", "עדיפא"]) ∧
    (moreStringent 4 5 = false ∧ moreStringent 5 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TerumaOrTitheTheStricter
