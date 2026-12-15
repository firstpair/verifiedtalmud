import VerifiedTalmud.Catalog
/-! 22a:1. Resolve the abbreviated Rav as Rav Sheshet from Keritot 21b and the aligned edition. Permission concerns eating what remains after any removal. Treat blood on the loaf as separated and blood between the teeth as still attached. -/
namespace Talmud.SheshetsDistinctionBetweenLoafAndTeeth
open Catalog

def words : List String := ["דפירש", "כי", "קאמר", "רב", "בדלא", "פירש", "כדתניא", "דם", "שעל", "גבי", "ככר", "גוררו", "ואוכלו", "של", "בין", "השינים", "מוצץ", "ובולע", "ואינו", "חושש"]

abbrev speaker := «rav-sheshet»
abbrev mayEat (separated removed : Bool) := !separated || removed

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 3).take 1 = ["רב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 1).take 5 = ["כי", "קאמר", "רב", "בדלא", "פירש"]) ∧
    (speaker = «rav-sheshet» ∧ (mayEat s true ≠ mayEat s false ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 7).take 6 = ["דם", "שעל", "גבי", "ככר", "גוררו", "ואוכלו"] ∧
     (words.drop 13).take 7 = ["של", "בין", "השינים", "מוצץ", "ובולע", "ואינו", "חושש"]) ∧
    (mayEat true false = false ∧ mayEat true true = true ∧ mayEat false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SheshetsDistinctionBetweenLoafAndTeeth
