import VerifiedTalmud.Catalog
/-! 54a:7. A true flag records drawing a figure on the property of a deceased convert. The garden beside the study hall was acquired in just this way, so equal acts give equal results. -/
namespace Talmud.FigureOnConvertProperty
open Catalog

def words : List String := ["אמר", "רב", "הצר", "צורה", "בנכסי", "הגר", "קנה", "דרב", "לא", "קני", "לגנתא", "דבי", "רב", "אלא", "בצורתא:"]

abbrev acquired (drewFigure : Bool) := drewFigure

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "הצר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 2).take 5 = ["הצר", "צורה", "בנכסי", "הגר", "קנה"]) ∧
    (acquired f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 8).take 7 = ["לא", "קני", "לגנתא", "דבי", "רב", "אלא", "בצורתא:"]) ∧
    (acquired a = acquired b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FigureOnConvertProperty
