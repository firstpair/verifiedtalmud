import VerifiedTalmud.Catalog
/-! 52b:1. The pair records persistence of the prohibition and of impurity respectively. Both branches retain the prohibition on the food offering. One proposal distinguishes rabbinic impurity from the Torah prohibition. The dilemma remains open. -/
namespace Talmud.TheUnresolvedImpurityOfFoodOfferings
open Catalog

def words : List String := ["כיון", "דאיסורה", "בטיל", "טומאה", "נמי", "בטלה", "כי", "קא", "מיבעיא", "ליה", "תקרובת", "לעבודת", "כוכבים", "של", "אוכלין", "מאי", "כיון", "דאיסוריה", "לא", "בטיל", "כדרב", "גידל", "טומאה", "נמי", "לא", "בטלה", "או", "דלמא", "איסור", "דאורייתא", "לא", "בטיל", "טומאה", "דרבנן", "בטיל", "תיקו"]

abbrev outcome (distinguish : Bool) := (true, !distinguish)

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 20).take 2 = ["כדרב", "גידל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-giddel» = true ∧
     (words.drop 16).take 6 = ["כיון", "דאיסוריה", "לא", "בטיל", "כדרב", "גידל"]) ∧
    ((outcome d).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-giddel» = true ∧
     (words.drop 28).take 8 = ["איסור", "דאורייתא", "לא", "בטיל", "טומאה", "דרבנן", "בטיל", "תיקו"]) ∧
    ((outcome d).1 = (outcome (!d)).1 ∧ (outcome d).2 ≠ (outcome (!d)).2) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheUnresolvedImpurityOfFoodOfferings
