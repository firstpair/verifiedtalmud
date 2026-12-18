import VerifiedTalmud.Catalog
/-! 36b:9. The aligned text identifies Rabbi Shimon ben Lakish from 36b:8. Treat the debate as varying the extension to further degrees with Torah-level susceptibility fixed. Model two proposed sufficient routes, ordinary preparation and sacred status. The verse alone does not distinguish them when ordinary preparation is available. -/
namespace Talmud.SacredSusceptibilityBeforeCounting
open Catalog

def words : List String := ["מכלל", "דחיבת", "הקדש", "דאורייתא", "מנא", "לן", "אילימא", "מדכתיב", "(ויקרא", "ז,", "יט)", "והבשר", "אשר", "יגע", "בכל", "טמא", "האי", "בשר", "דאתכשר", "במאי"]

abbrev counted1626 (susceptible extendSeries : Bool) := susceptible && extendSeries
def inPassage (p : Person) : Bool := [«rabbi-shimon-b-lakish»].contains p

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 4 = ["מכלל", "דחיבת", "הקדש", "דאורייתא"]) ∧
    (counted1626 s true ≠ counted1626 s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 16).take 4 = ["האי", "בשר", "דאתכשר", "במאי"]) ∧
    ((o || true) = (o || false) ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SacredSusceptibilityBeforeCounting
